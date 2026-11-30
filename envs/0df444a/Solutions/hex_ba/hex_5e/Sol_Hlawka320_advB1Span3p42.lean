-- Prove2me | solution 1 for Hlawka320.advB1Span3p42
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:43:00.713621+00:00
-- url     : https://prove2.me/submissions/6862af27-5d2a-43a0-80cc-b6508d427912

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
private def cap_adv320B1Span3p42_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p42_0_0_valid : cap_adv320B1Span3p42_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p42_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p42_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p42_0_1_valid : cap_adv320B1Span3p42_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p42_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p42_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p42_0_2_valid : cap_adv320B1Span3p42_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p42_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p42_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p42_0_3_valid : cap_adv320B1Span3p42_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p42_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p42_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p42_0_4_valid : cap_adv320B1Span3p42_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p42_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p42_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p42_0_5_valid : cap_adv320B1Span3p42_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p42_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p42_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p42_0_6_valid : cap_adv320B1Span3p42_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p42_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p42_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p42_0_7_valid : cap_adv320B1Span3p42_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p42_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p42_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p42_0_8_valid : cap_adv320B1Span3p42_0_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p42_0_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p42_0 : ChartReplay 128 30 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 240509861103817791769465560993480900030163762245971592776854023158035804618638229524171592671180776549002837306409742158383030349318372200992072626347196094220910291314122565548471916951873475135606880839606874332994524373786153162817837726497737719940288825506091186351931251168926608748612777138596224287251133685611203955892442963974760898143170725533449642137861182215610648941997232006022216576550086657445441683550836216094491811055254165351670895080760606170824375372897334433931053760901381096447680681777213711331513551395727048361680045543372946637826037168983700194014586323811922126147118793987613924278703803668018297107141084854963542754694686946445900429806870780608765967776396058426702967831809226353806952005806720775775657643037051174578101240593271173297816 j.val
  caps := ![cap_adv320B1Span3p42_0_0,cap_adv320B1Span3p42_0_1,cap_adv320B1Span3p42_0_2,cap_adv320B1Span3p42_0_3,cap_adv320B1Span3p42_0_4,cap_adv320B1Span3p42_0_5,cap_adv320B1Span3p42_0_6,cap_adv320B1Span3p42_0_7,cap_adv320B1Span3p42_0_8]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_0_0 : ReplayLeaf 30 9 := (decodeReplayLeaf 16 2383053626340416925921991219719117262985872933160658141348478772793732476536424456803576491838639535558647601950795155218364991182811761214174029140619938906205483783624222965905675322541327703796693110643879590908384010552850564976668968362737793 (-3964171266280312719/976562500000000000:ℚ) true)
private def leaf_adv320B1Span3p42_0_1 : ReplayLeaf 30 9 := (decodeReplayLeaf 16 3386117593669875773874574485582607298452628096006762444996166116770262167410652324956229271084770802835726041748649787638399102995506399482634630791690405887016931145613140469481782823659673907747905371760323617412689687459500019760088212688392321 (-392767497493210928631/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_0_2 : ReplayLeaf 30 9 := (decodeReplayLeaf 16 2326335078823438421282706780389016314936098185556299003948958685402169374297639062061703095481117419417510782958029797636755900922266709319799974737809178301672725144689430128317662998204843470091343128267116049872413700349936430655097345628135683 (-201187747428429748941/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_0_3 : ReplayLeaf 30 9 := (decodeReplayLeaf 16 2325947734906910233539723859878094185816679406810932041311464979807843462881840484648656696442425817386870478464599757573311821362549007588254653210327692798959993773820395245478792963321022458064430018295301018069884009292257682017339746752266369 (-1998537210120676170621/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_0_4 : ReplayLeaf 30 9 := (decodeReplayLeaf 16 3315046900447133057912297580681549268404227966625245723261254009615472122959697330715129324716754532234293698454147639000741690380902909796468846606487553400473653885338929320428550476201554331564406721693922579236915064149326154382824870374506752 (-38181622267032211893/10000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_0_5 : ReplayLeaf 30 9 := (decodeReplayLeaf 16 2721051188574870203839332951192371393051099748238652794039559955722550547859967586302425685150564314539928436447022808633192914060221284384694188534887434227681530254711069012440677072285429549176313467229640249150415555001140971995395202077372678 (-2042571947378753437257/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_0_6 : ReplayLeaf 30 9 := (decodeReplayLeaf 16 2227531827058103865456326898003803598730318120846463974900622760218805363017970810674928202244206917891325039127601653321821270089525589855523030158118189669349557532823689001652905894762923014894301830011429348510016604035459294626582211685380358 (-202351343996508847053/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_0_7 : ReplayLeaf 30 9 := (decodeReplayLeaf 16 1785847552034967189660875381171154129286980856034116484458200072005682423783208045068292068589995197058174139136332599801511357309278396241846393001757643842828234411684843588501156722019509670632424138637757297902837486664430630544365644262424839 (-1002026173528254896871/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_0_8 : ReplayLeaf 30 9 := (decodeReplayLeaf 16 1644007216022355514810012531509028229692824392126672143588426827774381055010135557535463321569595488757290017321227790765310854002588910796393134742722636082282507718203830062718507367847075568926475423145331074605570192169635316223704168469987588 (-2041306209942135191559/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_0 : ChartTree 30 9 :=
  .split 0 false
    (.split 1 true
      (.leaf leaf_adv320B1Span3p42_0_0)
      (.split 1 false
        (.leaf leaf_adv320B1Span3p42_0_1)
        (.split 2 true
          (.split 0 true
            (.leaf leaf_adv320B1Span3p42_0_2)
            (.leaf leaf_adv320B1Span3p42_0_3))
          (.leaf leaf_adv320B1Span3p42_0_4))))
    (.split 1 false
      (.leaf leaf_adv320B1Span3p42_0_5)
      (.split 1 true
        (.leaf leaf_adv320B1Span3p42_0_6)
        (.split 0 true
          (.leaf leaf_adv320B1Span3p42_0_7)
          (.leaf leaf_adv320B1Span3p42_0_8))))

private theorem support_adv320B1Span3p42_0 : ∀ j, ((model_adv320B1Span3p42_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_0_0_valid : leaf_adv320B1Span3p42_0_0.Valid model_adv320B1Span3p42_0 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false) leaf_adv320B1Span3p42_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_0_1_valid : leaf_adv320B1Span3p42_0_1.Valid model_adv320B1Span3p42_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false false) leaf_adv320B1Span3p42_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_0_2_valid : leaf_adv320B1Span3p42_0_2.Valid model_adv320B1Span3p42_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false) leaf_adv320B1Span3p42_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_0_3_valid : leaf_adv320B1Span3p42_0_3.Valid model_adv320B1Span3p42_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p42_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_0_4_valid : leaf_adv320B1Span3p42_0_4.Valid model_adv320B1Span3p42_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_adv320B1Span3p42_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_0_5_valid : leaf_adv320B1Span3p42_0_5.Valid model_adv320B1Span3p42_0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span3p42_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_0_6_valid : leaf_adv320B1Span3p42_0_6.Valid model_adv320B1Span3p42_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p42_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_0_7_valid : leaf_adv320B1Span3p42_0_7.Valid model_adv320B1Span3p42_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_adv320B1Span3p42_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_0_8_valid : leaf_adv320B1Span3p42_0_8.Valid model_adv320B1Span3p42_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p42_0_8 (by decide +kernel)

private theorem valid_adv320B1Span3p42_0 : tree_adv320B1Span3p42_0.Valid model_adv320B1Span3p42_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p42_0_0_valid,⟨leaf_adv320B1Span3p42_0_1_valid,⟨⟨leaf_adv320B1Span3p42_0_2_valid,leaf_adv320B1Span3p42_0_3_valid⟩,leaf_adv320B1Span3p42_0_4_valid⟩⟩⟩,⟨leaf_adv320B1Span3p42_0_5_valid,⟨leaf_adv320B1Span3p42_0_6_valid,⟨leaf_adv320B1Span3p42_0_7_valid,leaf_adv320B1Span3p42_0_8_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p42_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_0.orders model_adv320B1Span3p42_0.signs := by
    simpa only [model_adv320B1Span3p42_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_0.orders model_adv320B1Span3p42_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_0.orders model_adv320B1Span3p42_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p42_0_0_valid
    · exact cap_adv320B1Span3p42_0_1_valid
    · exact cap_adv320B1Span3p42_0_2_valid
    · exact cap_adv320B1Span3p42_0_3_valid
    · exact cap_adv320B1Span3p42_0_4_valid
    · exact cap_adv320B1Span3p42_0_5_valid
    · exact cap_adv320B1Span3p42_0_6_valid
    · exact cap_adv320B1Span3p42_0_7_valid
    · exact cap_adv320B1Span3p42_0_8_valid
  have hExtra : model_adv320B1Span3p42_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_0.extra.bound := by
    simp only [model_adv320B1Span3p42_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_0.signs i (model_adv320B1Span3p42_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_0 valid_adv320B1Span3p42_0
private def model_adv320B1Span3p42_1 : ChartReplay 128 26 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 6494333647314859892264851743914140087370679436207344761804680776481316996001127318933729544437590120905858520325179161053835217596231115966607289973765793893862878076997812713751744439456720658447875336867311337415743147543722358745488921285886621813544965695654625732358555701686473487932577144155834079062042211678212040732655872449497715290556430228663419524460528935315479879552065765099927622574123146558376360553522504778425878470398793286205238928105108050072403524505812791620307500925171662911977407450742528263796148462522728755081596012682146605274258507289598940826796250067945024779200141188885963499708933159926909245700288377829854046120871755738928599290973 j.val
  caps := ![cap_adv320B1Span3p42_0_1,cap_adv320B1Span3p42_0_0,cap_adv320B1Span3p42_0_2,cap_adv320B1Span3p42_0_4,cap_adv320B1Span3p42_0_7,cap_adv320B1Span3p42_0_3]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_1_0 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 2574169442947030721547408585948848191169507150728247050333891662186116169364015061103294167624136135960947518516833555515675430117519616622515317302207647510899277487912192882945477189794605069953965829993518305058626377233509375969411193940521091 (-2029055884022930810547/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_1_1 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 3305293132100781946503849055958144620946965186527882082304904428268872470361430369364459759982228463864470135546332094470331790262876955518391701940423328831752629317487577690927113793716412463761471870924514272825880349136625214417636587799539841 (-979818911029161061371/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_1_2 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 2817655428158580563603207826677378406231209731452444377065907827194214572923704833174610772330571004659105729619647883431025511801103079745065096615231138433500556004507517680414149280968862088373251198512363003603079154482515103068904692996141315 (-1014947832379872552777/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_1_3 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 2393012175661266062978881685407679501394629387308655933663077332758269745378604213725347024273629230942599736362707761912514627833140822558748678998533927066379435221174256415927069797023120568331062856405884982034685700717581300354560833000935940 (-63223761515300078721/15625000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_1_4 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 3096876370640119401191494917206649943419414058107563531513028294827638255097481555995613006336569225125913241742687459312442494427404830769840820371016628437033085176559073197585166828730079467191108658244443895608911162131014319387200509549777157 (-400871406981283127553/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_1_5 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 2926873805904896827528757964181516357992307269217083159774626743251704547310782420148490046636695915062619713547632824230090955451970901794340942460481041443984511961285479615625282193740707436331879978349138556367645697221675590728615654891155585 (-500315918319644882991/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_1_6 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 2323514144061291525515575398051840971007420795818930151308985949014421485921768603509840010848950539244649554759973657977392197784362190027047410173001092932726328561708310388460796360473219062540045272713719170515564415694927117955306486751993987 (-501677173179076430637/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_1_7 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 1429197235254856485210473977360787119845159248899956834645385734767983505173630072315574182419680758331266689566391575930413826434911471844007237448903375083278948056405191975020601986990687463379903354774288538921628265046103181693270277769330947 (-408161742436834528977/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_1_8 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 1950905445458102822189982690242507708261529630480390795349355166199789195006606669600220111700808638422479102686013999887985799654387025597068220548803898123651105374877926520041894274866624020726033295337322565494183170805632466023008130993479818 (-1013922650721188673711/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_1_9 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 2225054425273907515016615313774959082696177735448942155045512944654107418222061805279635910702451421416232870805285797285598601967897501495374132058044204075936671203112034693605610700498279525758003451083685915610734222739546451245974570165416072 (-204102340495171001409/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p42_1_10 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 1839892382045949676451490195762937258224800860488600533065201944314043282224131097701052837734978538849869536639170255137773737068554176879093187766225578450335678358679019667109985089859767610229408870080382392973178039211766799747396436939866883 (-2550286998117395037/625000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_1 : ChartTree 26 6 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.leaf leaf_adv320B1Span3p42_1_0)
        (.split 0 false
          (.leaf leaf_adv320B1Span3p42_1_1)
          (.leaf leaf_adv320B1Span3p42_1_2)))
      (.split 1 true
        (.leaf leaf_adv320B1Span3p42_1_3)
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_adv320B1Span3p42_1_4)
              (.leaf leaf_adv320B1Span3p42_1_5))
            (.split 0 true
              (.leaf leaf_adv320B1Span3p42_1_6)
              (.leaf leaf_adv320B1Span3p42_1_7)))
          (.leaf leaf_adv320B1Span3p42_1_8))))
    (.split 2 true
      (.leaf leaf_adv320B1Span3p42_1_9)
      (.leaf leaf_adv320B1Span3p42_1_10))

private theorem support_adv320B1Span3p42_1 : ∀ j, ((model_adv320B1Span3p42_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_1_0_valid : leaf_adv320B1Span3p42_1_0.Valid model_adv320B1Span3p42_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_adv320B1Span3p42_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_1_1_valid : leaf_adv320B1Span3p42_1_1.Valid model_adv320B1Span3p42_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false) leaf_adv320B1Span3p42_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_1_2_valid : leaf_adv320B1Span3p42_1_2.Valid model_adv320B1Span3p42_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true) leaf_adv320B1Span3p42_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_1_3_valid : leaf_adv320B1Span3p42_1_3.Valid model_adv320B1Span3p42_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B1Span3p42_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_1_4_valid : leaf_adv320B1Span3p42_1_4.Valid model_adv320B1Span3p42_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_adv320B1Span3p42_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_1_5_valid : leaf_adv320B1Span3p42_1_5.Valid model_adv320B1Span3p42_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p42_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_1_6_valid : leaf_adv320B1Span3p42_1_6.Valid model_adv320B1Span3p42_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p42_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_1_7_valid : leaf_adv320B1Span3p42_1_7.Valid model_adv320B1Span3p42_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv320B1Span3p42_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_1_8_valid : leaf_adv320B1Span3p42_1_8.Valid model_adv320B1Span3p42_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B1Span3p42_1_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_1_9_valid : leaf_adv320B1Span3p42_1_9.Valid model_adv320B1Span3p42_1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_adv320B1Span3p42_1_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p42_1_10_valid : leaf_adv320B1Span3p42_1_10.Valid model_adv320B1Span3p42_1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true) leaf_adv320B1Span3p42_1_10 (by decide +kernel)

private theorem valid_adv320B1Span3p42_1 : tree_adv320B1Span3p42_1.Valid model_adv320B1Span3p42_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B1Span3p42_1_0_valid,⟨leaf_adv320B1Span3p42_1_1_valid,leaf_adv320B1Span3p42_1_2_valid⟩⟩,⟨leaf_adv320B1Span3p42_1_3_valid,⟨⟨⟨leaf_adv320B1Span3p42_1_4_valid,leaf_adv320B1Span3p42_1_5_valid⟩,⟨leaf_adv320B1Span3p42_1_6_valid,leaf_adv320B1Span3p42_1_7_valid⟩⟩,leaf_adv320B1Span3p42_1_8_valid⟩⟩⟩,⟨leaf_adv320B1Span3p42_1_9_valid,leaf_adv320B1Span3p42_1_10_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p42_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_1.orders model_adv320B1Span3p42_1.signs := by
    simpa only [model_adv320B1Span3p42_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_1.orders model_adv320B1Span3p42_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_1.orders model_adv320B1Span3p42_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p42_0_1_valid
    · exact cap_adv320B1Span3p42_0_0_valid
    · exact cap_adv320B1Span3p42_0_2_valid
    · exact cap_adv320B1Span3p42_0_4_valid
    · exact cap_adv320B1Span3p42_0_7_valid
    · exact cap_adv320B1Span3p42_0_3_valid
  have hExtra : model_adv320B1Span3p42_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_1.extra.bound := by
    simp only [model_adv320B1Span3p42_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_1.signs i (model_adv320B1Span3p42_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_1 valid_adv320B1Span3p42_1

private def model_adv320B1Span3p42_2 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_2_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 14 161391032586955450218668303037688647634761645864864282664510959078731149343718550554413731994081590860821002736366718251621790756072343770824606313908316932462812195338236828361199425056705243903103981253350791573505 (-241105109365574932343/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_2 : ChartTree 1 0 :=
  .leaf leaf_adv320B1Span3p42_2_0

private theorem support_adv320B1Span3p42_2 : ∀ j, ((model_adv320B1Span3p42_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_2_0_valid : leaf_adv320B1Span3p42_2_0.Valid model_adv320B1Span3p42_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_2_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_2 : tree_adv320B1Span3p42_2.Valid model_adv320B1Span3p42_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_2_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_2.orders model_adv320B1Span3p42_2.signs := by
    simpa only [model_adv320B1Span3p42_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_2.orders model_adv320B1Span3p42_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_2.orders model_adv320B1Span3p42_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_2.extra.bound := by
    simp only [model_adv320B1Span3p42_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_2.signs i (model_adv320B1Span3p42_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_2 valid_adv320B1Span3p42_2

private def model_adv320B1Span3p42_3 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_3_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 150177048256520316927883724024430513638179752728517876089934560865965345922534064676958199121139993692288169295344363588479604511329554162660312413374125334802218529032549611899101696475191145024541253915034263998498 (-964420433893642394751/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_3 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p42_3_0

private theorem support_adv320B1Span3p42_3 : ∀ j, ((model_adv320B1Span3p42_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_3_0_valid : leaf_adv320B1Span3p42_3_0.Valid model_adv320B1Span3p42_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_3_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_3 : tree_adv320B1Span3p42_3.Valid model_adv320B1Span3p42_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_3_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_3.orders model_adv320B1Span3p42_3.signs := by
    simpa only [model_adv320B1Span3p42_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_3.orders model_adv320B1Span3p42_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_3.orders model_adv320B1Span3p42_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_3.extra.bound := by
    simp only [model_adv320B1Span3p42_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_3.signs i (model_adv320B1Span3p42_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_3 valid_adv320B1Span3p42_3

private def model_adv320B1Span3p42_4 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 467306238305200436770058873423550259282406635819976903683942961914359969871647529005645976243213455681656536379619412404039385490571380617476186461811459541013521550682511953493279744785992384423110350577092692212374979525003669504 (-229945086575756019837/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_4 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p42_4_0

private theorem support_adv320B1Span3p42_4 : ∀ j, ((model_adv320B1Span3p42_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_4_0_valid : leaf_adv320B1Span3p42_4_0.Valid model_adv320B1Span3p42_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_4_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_4 : tree_adv320B1Span3p42_4.Valid model_adv320B1Span3p42_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_4_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_4.orders model_adv320B1Span3p42_4.signs := by
    simpa only [model_adv320B1Span3p42_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_4.orders model_adv320B1Span3p42_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_4.orders model_adv320B1Span3p42_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_4.extra.bound := by
    simp only [model_adv320B1Span3p42_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_4.signs i (model_adv320B1Span3p42_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_4 valid_adv320B1Span3p42_4

private def model_adv320B1Span3p42_5 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1959338191585734361393281419662096452885146715215010915925656002733995904384123088369552230227538507801750920948928381263461695849826714979818614537503981054927563076122941173986797632910583124942241187310694531386127083738979075656368458391736320 (-181908951053735051259/50000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_5 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p42_5_0

private theorem support_adv320B1Span3p42_5 : ∀ j, ((model_adv320B1Span3p42_5.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_5_0_valid : leaf_adv320B1Span3p42_5_0.Valid model_adv320B1Span3p42_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_5_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_5 : tree_adv320B1Span3p42_5.Valid model_adv320B1Span3p42_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_5_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_5 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_5.orders model_adv320B1Span3p42_5.signs := by
    simpa only [model_adv320B1Span3p42_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_5.orders model_adv320B1Span3p42_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_5.orders model_adv320B1Span3p42_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_5.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_5.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_5.extra.bound := by
    simp only [model_adv320B1Span3p42_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_5.signs i (model_adv320B1Span3p42_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_5 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_5 valid_adv320B1Span3p42_5

private def model_adv320B1Span3p42_6 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 321213074985939951887786189914002099527447076464597450279071790123846719134318 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_6_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 638000544526555055187218794196583900223611384453046114406301160081094419596354504236866859755618918286476613621510064157541748088840758007588116446159693179931144278533290240327308060200142776036127226181487503340760601580667140356971488934801408 (-38669894769482379591/10000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_6 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p42_6_0

private theorem support_adv320B1Span3p42_6 : ∀ j, ((model_adv320B1Span3p42_6.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_6_0_valid : leaf_adv320B1Span3p42_6_0.Valid model_adv320B1Span3p42_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_6) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_6_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_6 : tree_adv320B1Span3p42_6.Valid model_adv320B1Span3p42_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_6_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_6 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_6.orders model_adv320B1Span3p42_6.signs := by
    simpa only [model_adv320B1Span3p42_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_6.orders model_adv320B1Span3p42_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_6.orders model_adv320B1Span3p42_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_6.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_6.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_6.extra.bound := by
    simp only [model_adv320B1Span3p42_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_6.signs i (model_adv320B1Span3p42_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_6 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_6 valid_adv320B1Span3p42_6

private def model_adv320B1Span3p42_7 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1701226358537347759344762623562413128941286098214204 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_7_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 8 24942243994775842308391839575507238426022314060790313179039708411615264631543547791601389417012967129125626003589623865344 (-2029989744614494941/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_7 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p42_7_0

private theorem support_adv320B1Span3p42_7 : ∀ j, ((model_adv320B1Span3p42_7.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_7_0_valid : leaf_adv320B1Span3p42_7_0.Valid model_adv320B1Span3p42_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_7) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_7_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_7 : tree_adv320B1Span3p42_7.Valid model_adv320B1Span3p42_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_7_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_7 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_7.orders model_adv320B1Span3p42_7.signs := by
    simpa only [model_adv320B1Span3p42_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_7.orders model_adv320B1Span3p42_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_7.orders model_adv320B1Span3p42_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_7.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_7.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_7.extra.bound := by
    simp only [model_adv320B1Span3p42_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_7.signs i (model_adv320B1Span3p42_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_7 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_7 valid_adv320B1Span3p42_7

private def model_adv320B1Span3p42_8 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_8_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2228192663754107000905565802048717596187156431375468260144683269845467625765022027014800789534445849982761555929454337003967363538246913744752510320462442824137458399072052805161989351224484122265849519400808164753370150445637111886882522127237120 (-3626930763577663797/976562500000000000:ℚ) true)

private def tree_adv320B1Span3p42_8 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p42_8_0

private theorem support_adv320B1Span3p42_8 : ∀ j, ((model_adv320B1Span3p42_8.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_8_0_valid : leaf_adv320B1Span3p42_8_0.Valid model_adv320B1Span3p42_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_8_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_8 : tree_adv320B1Span3p42_8.Valid model_adv320B1Span3p42_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_8_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_8 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_8.orders model_adv320B1Span3p42_8.signs := by
    simpa only [model_adv320B1Span3p42_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_8.orders model_adv320B1Span3p42_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_8.orders model_adv320B1Span3p42_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_8.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_8.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_8.extra.bound := by
    simp only [model_adv320B1Span3p42_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_8.signs i (model_adv320B1Span3p42_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_8 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_8 valid_adv320B1Span3p42_8

private def model_adv320B1Span3p42_9 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_9_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2236311622499422547052947723221329693008935855127012654288697068953704036658953980707959100563467893023297306009031187113690736775084170269585265480676011374999446656294515799400850288793528987733238633147764754723022063482034707546682339105386496 (-31592474745149129031/7812500000000000000:ℚ) true)

private def tree_adv320B1Span3p42_9 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p42_9_0

private theorem support_adv320B1Span3p42_9 : ∀ j, ((model_adv320B1Span3p42_9.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_9_0_valid : leaf_adv320B1Span3p42_9_0.Valid model_adv320B1Span3p42_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_9) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_9_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_9 : tree_adv320B1Span3p42_9.Valid model_adv320B1Span3p42_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_9_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_9 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_9.orders model_adv320B1Span3p42_9.signs := by
    simpa only [model_adv320B1Span3p42_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_9.orders model_adv320B1Span3p42_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_9.orders model_adv320B1Span3p42_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_9.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_9.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_9.extra.bound := by
    simp only [model_adv320B1Span3p42_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_9.signs i (model_adv320B1Span3p42_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_9 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_9 valid_adv320B1Span3p42_9

private def model_adv320B1Span3p42_10 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_10_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29555657428210965563258664083985034543055255397023397259519628663204673790151114496822420379818660167246564432465669671812161518078268391143266533376213375787181263029458175624142186526039152240254976 (-15027018293418879/3906250000000000:ℚ) true)

private def tree_adv320B1Span3p42_10 : ChartTree 0 0 :=
  .leaf leaf_adv320B1Span3p42_10_0

private theorem support_adv320B1Span3p42_10 : ∀ j, ((model_adv320B1Span3p42_10.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_10_0_valid : leaf_adv320B1Span3p42_10_0.Valid model_adv320B1Span3p42_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_10) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_10_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_10 : tree_adv320B1Span3p42_10.Valid model_adv320B1Span3p42_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_10_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_10 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_10.orders model_adv320B1Span3p42_10.signs := by
    simpa only [model_adv320B1Span3p42_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_10.orders model_adv320B1Span3p42_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_10.orders model_adv320B1Span3p42_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_10.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_10.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_10.extra.bound := by
    simp only [model_adv320B1Span3p42_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_10.signs i (model_adv320B1Span3p42_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_10 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_10 valid_adv320B1Span3p42_10

private def model_adv320B1Span3p42_11 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 140755157108058531284465100768711163744021684205402463461062811804710229927083882156811490425731090589230079907672555349555741386048852806187297449959038396 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_11_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 196668736578831027514250896261352827201889225725770477263140541424657575187910565114151171151067178764346184425337577897760737564939955925530053218531306194137022788887495944538948925045221668731395418417376214345905365817882068872716449406423040 (-197234572436137132491/50000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_11 : ChartTree 6 0 :=
  .leaf leaf_adv320B1Span3p42_11_0

private theorem support_adv320B1Span3p42_11 : ∀ j, ((model_adv320B1Span3p42_11.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_11_0_valid : leaf_adv320B1Span3p42_11_0.Valid model_adv320B1Span3p42_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_11) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_11_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_11 : tree_adv320B1Span3p42_11.Valid model_adv320B1Span3p42_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_11_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_11 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_11.orders model_adv320B1Span3p42_11.signs := by
    simpa only [model_adv320B1Span3p42_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_11.orders model_adv320B1Span3p42_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_11.orders model_adv320B1Span3p42_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_11.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_11.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_11.extra.bound := by
    simp only [model_adv320B1Span3p42_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_11.signs i (model_adv320B1Span3p42_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_11 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_11 valid_adv320B1Span3p42_11

private def model_adv320B1Span3p42_12 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_12_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 715325676128129591336879472482471500098555177372188526356561897911400702231152857606105642172207250981983970859014170604183286144357944642939430101733200917456287706403874317899240493372771324611457379393252760456129211822004002850 (-185523227073769159251/50000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_12 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p42_12_0

private theorem support_adv320B1Span3p42_12 : ∀ j, ((model_adv320B1Span3p42_12.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_12_0_valid : leaf_adv320B1Span3p42_12_0.Valid model_adv320B1Span3p42_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_12) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_12_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_12 : tree_adv320B1Span3p42_12.Valid model_adv320B1Span3p42_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_12_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_12 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_12.orders model_adv320B1Span3p42_12.signs := by
    simpa only [model_adv320B1Span3p42_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_12.orders model_adv320B1Span3p42_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_12.orders model_adv320B1Span3p42_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_12.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_12.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_12.extra.bound := by
    simp only [model_adv320B1Span3p42_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_12.signs i (model_adv320B1Span3p42_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_12 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_12 valid_adv320B1Span3p42_12

private def model_adv320B1Span3p42_13 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3335814014647435974969282163207731357013081863953077514256151460213641858880264394985541770337903813859697895890049051265676793916699347367832750140903981588361339353012484321511547481664510699554549768849283481037216770865653134869880292756721698 (-2401300687707176283/625000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_13 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p42_13_0

private theorem support_adv320B1Span3p42_13 : ∀ j, ((model_adv320B1Span3p42_13.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_13_0_valid : leaf_adv320B1Span3p42_13_0.Valid model_adv320B1Span3p42_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_13) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_13_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_13 : tree_adv320B1Span3p42_13.Valid model_adv320B1Span3p42_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_13_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_13 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_13.orders model_adv320B1Span3p42_13.signs := by
    simpa only [model_adv320B1Span3p42_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_13.orders model_adv320B1Span3p42_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_13.orders model_adv320B1Span3p42_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_13.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_13.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_13.extra.bound := by
    simp only [model_adv320B1Span3p42_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_13.signs i (model_adv320B1Span3p42_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_13 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_13 valid_adv320B1Span3p42_13

private def model_adv320B1Span3p42_14 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 3571492071678669738985286839993206633729192142594928 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_14_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 137873979499297254114982250256139123772408348605884971973388653960776334346314709321038768346604140359690787915228608444734766511467260647682214362161324650850973596414486452176566381013213852030695805827154838646784 (-101172911617482603597/25000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_14 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p42_14_0

private theorem support_adv320B1Span3p42_14 : ∀ j, ((model_adv320B1Span3p42_14.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_14_0_valid : leaf_adv320B1Span3p42_14_0.Valid model_adv320B1Span3p42_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_14) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_14_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_14 : tree_adv320B1Span3p42_14.Valid model_adv320B1Span3p42_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_14_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_14 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_14.orders model_adv320B1Span3p42_14.signs := by
    simpa only [model_adv320B1Span3p42_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_14.orders model_adv320B1Span3p42_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_14.orders model_adv320B1Span3p42_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_14.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_14.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_14.extra.bound := by
    simp only [model_adv320B1Span3p42_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_14.signs i (model_adv320B1Span3p42_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_14 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_14 valid_adv320B1Span3p42_14

private def model_adv320B1Span3p42_15 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 896673872386768805088416790841974361523805968545927409919869601505487709400000097266973496224846466823953842143399853749524038432 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_15_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 2331686264593549946274701456957979479303493514185956076727585235218618144959314387567576327406951196863851615858157741637694988409150307361228037741424343941645427326826804899317779078811208290852314885083248532644482357426731124282345099946864640 (-253036222161527604249/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_15 : ChartTree 5 0 :=
  .leaf leaf_adv320B1Span3p42_15_0

private theorem support_adv320B1Span3p42_15 : ∀ j, ((model_adv320B1Span3p42_15.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_15_0_valid : leaf_adv320B1Span3p42_15_0.Valid model_adv320B1Span3p42_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_15) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_15_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_15 : tree_adv320B1Span3p42_15.Valid model_adv320B1Span3p42_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_15_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_15 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_15.orders model_adv320B1Span3p42_15.signs := by
    simpa only [model_adv320B1Span3p42_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_15.orders model_adv320B1Span3p42_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_15.orders model_adv320B1Span3p42_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_15.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_15.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_15.extra.bound := by
    simp only [model_adv320B1Span3p42_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_15.signs i (model_adv320B1Span3p42_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_15 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_15 valid_adv320B1Span3p42_15

private def model_adv320B1Span3p42_16 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2240295851676954478019221576524066970048707376977584 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_16_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 712904316495813699719775109000962465428094832227069822429208867269714661268522522614801021095692019147840371613094772910601897753655057422804928426238440256646721872372236707740070698332597289444079876554297980393954509703995068450 (-1848952391710729716057/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_16 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p42_16_0

private theorem support_adv320B1Span3p42_16 : ∀ j, ((model_adv320B1Span3p42_16.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_16_0_valid : leaf_adv320B1Span3p42_16_0.Valid model_adv320B1Span3p42_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_16) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_16_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_16 : tree_adv320B1Span3p42_16.Valid model_adv320B1Span3p42_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_16_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_16 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_16.orders model_adv320B1Span3p42_16.signs := by
    simpa only [model_adv320B1Span3p42_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_16.orders model_adv320B1Span3p42_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_16.orders model_adv320B1Span3p42_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_16.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_16.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_16.extra.bound := by
    simp only [model_adv320B1Span3p42_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_16.signs i (model_adv320B1Span3p42_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_16 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_16 valid_adv320B1Span3p42_16

private def model_adv320B1Span3p42_17 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 68757013295427409424212578348233723165145146670080393958429300631144010789400 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_17_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3108599208857887479057275284146521160615260057267043129872063114894357743379864679987572386440164485176968941231485679420907689834572952790521526786500415752280651584101679117361723532605968424173562363710002472181677528690686485126569792963760162 (-47201763168278276451/12500000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_17 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p42_17_0

private theorem support_adv320B1Span3p42_17 : ∀ j, ((model_adv320B1Span3p42_17.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_17_0_valid : leaf_adv320B1Span3p42_17_0.Valid model_adv320B1Span3p42_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_17) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_17_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_17 : tree_adv320B1Span3p42_17.Valid model_adv320B1Span3p42_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_17_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_17 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_17.orders model_adv320B1Span3p42_17.signs := by
    simpa only [model_adv320B1Span3p42_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_17.orders model_adv320B1Span3p42_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_17.orders model_adv320B1Span3p42_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_17.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_17.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_17.extra.bound := by
    simp only [model_adv320B1Span3p42_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_17.signs i (model_adv320B1Span3p42_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_17 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_17 valid_adv320B1Span3p42_17

private def model_adv320B1Span3p42_18 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2204182577470411365666081809585499128086207331859052 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_18_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2941048233397865503022104208923730400498172272244609335525474959800364506482276234478534872966243226678715077368751234447409703245922206573026838671485018736678517272770625264441291274913654902844861949663930038342189427151491158956859285438013474 (-997048912623056130627/250000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_18 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p42_18_0

private theorem support_adv320B1Span3p42_18 : ∀ j, ((model_adv320B1Span3p42_18.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_18_0_valid : leaf_adv320B1Span3p42_18_0.Valid model_adv320B1Span3p42_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_18) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_18_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_18 : tree_adv320B1Span3p42_18.Valid model_adv320B1Span3p42_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_18_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_18 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_18.orders model_adv320B1Span3p42_18.signs := by
    simpa only [model_adv320B1Span3p42_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_18.orders model_adv320B1Span3p42_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_18.orders model_adv320B1Span3p42_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_18.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_18.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_18.extra.bound := by
    simp only [model_adv320B1Span3p42_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_18.signs i (model_adv320B1Span3p42_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_18 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_18 valid_adv320B1Span3p42_18

private def model_adv320B1Span3p42_19 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1056324682283062006698384708100096585615441448932079905964220468351444205273513617239496113800458123242658825715648388685331023548 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_19_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 2522549608294312316780579480244381875731963025919948222890404106762673964784918626402809077433077137247886387700274349871955516502526660291788781853763935814653595624920385895462263952280741781376018579780194930006243794004629414682775967307714560 (-2037569310795264048099/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_19 : ChartTree 5 0 :=
  .leaf leaf_adv320B1Span3p42_19_0

private theorem support_adv320B1Span3p42_19 : ∀ j, ((model_adv320B1Span3p42_19.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_19_0_valid : leaf_adv320B1Span3p42_19_0.Valid model_adv320B1Span3p42_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_19) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_19_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_19 : tree_adv320B1Span3p42_19.Valid model_adv320B1Span3p42_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_19_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_19 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_19.orders model_adv320B1Span3p42_19.signs := by
    simpa only [model_adv320B1Span3p42_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_19.orders model_adv320B1Span3p42_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_19.orders model_adv320B1Span3p42_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_19.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_19.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_19.extra.bound := by
    simp only [model_adv320B1Span3p42_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_19.signs i (model_adv320B1Span3p42_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_19 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_19 valid_adv320B1Span3p42_19

private def model_adv320B1Span3p42_20 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 274647369703226539579955365266592008739604527188168646017255616551587667878440 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_20_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3243533461484820287258260665671483566547278350331640530601129230091873378733976995669205482607355193660291072990457215595584761084974566365097372080276469301967394652918045392226379902234163365273886626831399986359838441256879730319537872651477026 (-1867897718981406479409/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_20 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p42_20_0

private theorem support_adv320B1Span3p42_20 : ∀ j, ((model_adv320B1Span3p42_20.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_20_0_valid : leaf_adv320B1Span3p42_20_0.Valid model_adv320B1Span3p42_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_20) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_20_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_20 : tree_adv320B1Span3p42_20.Valid model_adv320B1Span3p42_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_20_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_20 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_20.orders model_adv320B1Span3p42_20.signs := by
    simpa only [model_adv320B1Span3p42_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_20.orders model_adv320B1Span3p42_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_20.orders model_adv320B1Span3p42_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_20.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_20.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_20.extra.bound := by
    simp only [model_adv320B1Span3p42_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_20.signs i (model_adv320B1Span3p42_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_20 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_20 valid_adv320B1Span3p42_20

private def model_adv320B1Span3p42_21 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_21_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 784127416840956683305009982460706247966246484744738081516017948749024010974213061410396649297758479115969773059422512892019603892856723013776446705842728385861114852597086044219372860110456109421115205118207341131878067428265689122 (-406734589993793860119/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_21 : ChartTree 1 0 :=
  .leaf leaf_adv320B1Span3p42_21_0

private theorem support_adv320B1Span3p42_21 : ∀ j, ((model_adv320B1Span3p42_21.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_21_0_valid : leaf_adv320B1Span3p42_21_0.Valid model_adv320B1Span3p42_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_21) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_21_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_21 : tree_adv320B1Span3p42_21.Valid model_adv320B1Span3p42_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_21_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_21 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_21.orders model_adv320B1Span3p42_21.signs := by
    simpa only [model_adv320B1Span3p42_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_21.orders model_adv320B1Span3p42_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_21.orders model_adv320B1Span3p42_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_21.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_21.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_21.extra.bound := by
    simp only [model_adv320B1Span3p42_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_21.signs i (model_adv320B1Span3p42_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_21 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_21 valid_adv320B1Span3p42_21

private def model_adv320B1Span3p42_22 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 272957339081583788864046464296927113783390709546524893566421137329515827522948 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_22_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3374705521390383479876485008280446126056050019593940947742471756319479304151092260707517912292806923396542069146911280950270498467107566170217250438022839907806226317600799434153784124501007632440866031101485748740364516678324605108554817340440610 (-123484301464106311101/31250000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_22 : ChartTree 3 0 :=
  .leaf leaf_adv320B1Span3p42_22_0

private theorem support_adv320B1Span3p42_22 : ∀ j, ((model_adv320B1Span3p42_22.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_22_0_valid : leaf_adv320B1Span3p42_22_0.Valid model_adv320B1Span3p42_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_22) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_22_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_22 : tree_adv320B1Span3p42_22.Valid model_adv320B1Span3p42_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_22_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_22 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_22.orders model_adv320B1Span3p42_22.signs := by
    simpa only [model_adv320B1Span3p42_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_22.orders model_adv320B1Span3p42_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_22.orders model_adv320B1Span3p42_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_22.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_22.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_22.extra.bound := by
    simp only [model_adv320B1Span3p42_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_22.signs i (model_adv320B1Span3p42_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_22 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_22 valid_adv320B1Span3p42_22

private def model_adv320B1Span3p42_23 : ChartReplay 128 7 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 11013543771162375461780138074817654941581080371976755960317908043931448889447822356579735639944771592396294906422757236030657670633772523632007545644311043335041171799226683577473852 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_23_0 : ReplayLeaf 7 0 := (decodeReplayLeaf 16 2633685248565532643733666021901852455610542513998726279875320661474095569704393090568277370322569353086345997002289349781940593007539310265281034887594979003697736421366899844120888741816733433560303130960316807163937564529019481528221335313920000 (-2010767931562242279/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_23 : ChartTree 7 0 :=
  .leaf leaf_adv320B1Span3p42_23_0

private theorem support_adv320B1Span3p42_23 : ∀ j, ((model_adv320B1Span3p42_23.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_23_0_valid : leaf_adv320B1Span3p42_23_0.Valid model_adv320B1Span3p42_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_23) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_23_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_23 : tree_adv320B1Span3p42_23.Valid model_adv320B1Span3p42_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_23_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_23 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_23.orders model_adv320B1Span3p42_23.signs := by
    simpa only [model_adv320B1Span3p42_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_23.orders model_adv320B1Span3p42_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_23.orders model_adv320B1Span3p42_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_23.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_23.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_23.extra.bound := by
    simp only [model_adv320B1Span3p42_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_23.signs i (model_adv320B1Span3p42_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_23 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_23 valid_adv320B1Span3p42_23

private def model_adv320B1Span3p42_24 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 12907956620291975943801392528649675187703099641303579510226913484735132674762541293077064026595114646124 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_24_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 759224926666867247763129470115257677212983724205505716085445411635878088904732029390794651685554951182311458828496735032008527884049529974770218307021573672735793358003195497702143522120592238880588152316136622605693846094418845730 (-393817426194971853/100000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_24 : ChartTree 4 0 :=
  .leaf leaf_adv320B1Span3p42_24_0

private theorem support_adv320B1Span3p42_24 : ∀ j, ((model_adv320B1Span3p42_24.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_24_0_valid : leaf_adv320B1Span3p42_24_0.Valid model_adv320B1Span3p42_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_24) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_24_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_24 : tree_adv320B1Span3p42_24.Valid model_adv320B1Span3p42_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_24_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_24 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_24.orders model_adv320B1Span3p42_24.signs := by
    simpa only [model_adv320B1Span3p42_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_24.orders model_adv320B1Span3p42_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_24.orders model_adv320B1Span3p42_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_24.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_24.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_24.extra.bound := by
    simp only [model_adv320B1Span3p42_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_24.signs i (model_adv320B1Span3p42_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_24 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_24 valid_adv320B1Span3p42_24

private def model_adv320B1Span3p42_25 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 12526203538556574357662990597735244600316311559015083360412602901571623054202421003266456084986343750252 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_25_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 15 740086746189694900160690681654917525599852198409088092189714924983070166081507973100016103073799483281792371183553646662242239064242423484641722296873344092978489065795071429419398224550451598709963316614417617140221165641615220770 (-239931415940459396541/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_25 : ChartTree 4 0 :=
  .leaf leaf_adv320B1Span3p42_25_0

private theorem support_adv320B1Span3p42_25 : ∀ j, ((model_adv320B1Span3p42_25.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_25_0_valid : leaf_adv320B1Span3p42_25_0.Valid model_adv320B1Span3p42_25 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_25) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_25_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_25 : tree_adv320B1Span3p42_25.Valid model_adv320B1Span3p42_25 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_25_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_25 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_25.orders model_adv320B1Span3p42_25.signs := by
    simpa only [model_adv320B1Span3p42_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_25.orders model_adv320B1Span3p42_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_25.orders model_adv320B1Span3p42_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_25.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_25.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_25.extra.bound := by
    simp only [model_adv320B1Span3p42_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_25.signs i (model_adv320B1Span3p42_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_25 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_25 valid_adv320B1Span3p42_25

private def model_adv320B1Span3p42_26 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_26_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 782582581980988853982360154298268173137090360447553386228152729473156861436844053648706797977431582680743987341333458013074977305766612902314543145335192787899453477496954831114455165111964770863997245208932444407153210198650277922 (-101483317324380183927/25000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_26 : ChartTree 1 0 :=
  .leaf leaf_adv320B1Span3p42_26_0

private theorem support_adv320B1Span3p42_26 : ∀ j, ((model_adv320B1Span3p42_26.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_26_0_valid : leaf_adv320B1Span3p42_26_0.Valid model_adv320B1Span3p42_26 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_26) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_26_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_26 : tree_adv320B1Span3p42_26.Valid model_adv320B1Span3p42_26 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_26_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_26 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_26.orders model_adv320B1Span3p42_26.signs := by
    simpa only [model_adv320B1Span3p42_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_26.orders model_adv320B1Span3p42_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_26.orders model_adv320B1Span3p42_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_26.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_26.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_26.extra.bound := by
    simp only [model_adv320B1Span3p42_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_26.signs i (model_adv320B1Span3p42_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_26 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_26 valid_adv320B1Span3p42_26

private def model_adv320B1Span3p42_27 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 984391694391842342158525504367226683248763382486648 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B1Span3p42_27_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 143645744522681834521857568183109342410827001928179356421945344585058872445600171551086021126573976013017183536903465756767949395734109968615226035883033622106712930538043330824196654654197155920511019335392220565504 (-405681485360661989913/100000000000000000000:ℚ) true)

private def tree_adv320B1Span3p42_27 : ChartTree 2 0 :=
  .leaf leaf_adv320B1Span3p42_27_0

private theorem support_adv320B1Span3p42_27 : ∀ j, ((model_adv320B1Span3p42_27.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p42_27_0_valid : leaf_adv320B1Span3p42_27_0.Valid model_adv320B1Span3p42_27 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p42_27) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B1Span3p42_27_0 (by decide +kernel)

private theorem valid_adv320B1Span3p42_27 : tree_adv320B1Span3p42_27.Valid model_adv320B1Span3p42_27 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B1Span3p42_27_0_valid

theorem middlePrimal_replay_adv320B1Span3p42_27 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p42_27.orders model_adv320B1Span3p42_27.signs := by
    simpa only [model_adv320B1Span3p42_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p42_27.orders model_adv320B1Span3p42_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p42_27.orders model_adv320B1Span3p42_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p42_27.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B1Span3p42_27.extra.eval (chartPoint p X)≤model_adv320B1Span3p42_27.extra.bound := by
    simp only [model_adv320B1Span3p42_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p42_27.signs i (model_adv320B1Span3p42_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p42_27 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p42_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p42_27 valid_adv320B1Span3p42_27
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 28) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 28 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 28 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p42_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_4 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_5 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_6 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_7 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_8 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_9 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_10 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_11 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_12 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_13 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_14 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_15 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_16 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_17 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_18 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_19 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_20 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_21 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_22 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_23 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_24 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_25 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_26 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p42_27 p ha hb X h

#print axioms solution
