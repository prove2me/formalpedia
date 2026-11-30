-- Prove2me | solution 1 for Hlawka320.advB1Span3p73
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:43:49.896338+00:00
-- url     : https://prove2.me/submissions/7e6c222a-41e5-495f-a63f-31264ef62c7e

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
private def cap_adv320B1Span3p73_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_0_0_valid : cap_adv320B1Span3p73_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_0_1_valid : cap_adv320B1Span3p73_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_0_2_valid : cap_adv320B1Span3p73_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(5568793/50000000:ℚ),(672221/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_0_3_valid : cap_adv320B1Span3p73_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(1240213/20000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_0_4_valid : cap_adv320B1Span3p73_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_0_5_valid : cap_adv320B1Span3p73_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_0_6_valid : cap_adv320B1Span3p73_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p73_0 : ChartReplay 128 25 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 29150119654513276469215109890855272913245291371313977963932719859164551543720696849120388942789878792687623040553383921010228282454879187477114235648676156011097793910717089590073431828565568769274476995423850581994026561508429371228873923563077721778080964061688985735169388593846425568056934302320751523041849122376588955125382137050480693331956843028881632567014995608246518715957733900580202073676631615205743522033462007865590088120250182707893650910578237525612561504475212435345267956492621702548802718151823421995856524184823461091757671852639053204124581811235597318302208854305048024283947375884599994548486195496789194053877211834479256 j.val
  caps := ![cap_adv320B1Span3p73_0_0,cap_adv320B1Span3p73_0_1,cap_adv320B1Span3p73_0_2,cap_adv320B1Span3p73_0_3,cap_adv320B1Span3p73_0_4,cap_adv320B1Span3p73_0_5,cap_adv320B1Span3p73_0_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p73_0_0 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3546748498542068148413162890510276778191717552763369886544290017018272758184838153532422038652786430397849239235040019275663907453353732154915510405840810831805369669862125809296539301182288121946886293020753215403896289586224214191229751453782144 (-2042514267567055053/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_0_1 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3507431254705739740678419239148136272933843498993636509021939332885712479631021884136307439678843494825410831889679183157886016972023125183007036006405686030212626883572473734492591023591101902503488339712830985758560658847219053433306817254641792 (-1009936042136984607/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_0_2 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3364412008532007875579022602832334454846592004105530467098926886811854297008207362412194930046400376706135788533332781067739634345899843926828666958600059483628771392442880005249421986016673861135368082095540678898046274063447408675546806602227842 (-1937509704223662573/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_0_3 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3240450286217554788510644187175033653073982727159968869953985710282723672832158800806033675190714108189051038278131191504454168333381887812197694737651985659651927874897815284163659409032178132081304598675460968281701749664667076149760966976897152 (-186612214299416779749/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_0_4 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3048975829412791483336863452888187414144189637106587263236539698346225266237925599828823723843128132876735287136150262054661438669935858845748694991016128442433576946660693436822817930350541562692224288262032333442348737195247053015078156048715906 (-1755855146286107097/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_0_5 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3439256407219788992798954904736884379833284443111922008237588764183661062794590712543172806515181622906183787031774187037643537240566681949527484305632873389184615666598323389593187712933503575262228913259242987442482360792163709802362738433769600 (-247576417013077197/62500000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_0_6 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3308799491862152430123154802979870563618613811711933416204033292581106643595218283784827022452067391974560713995794520635200173788252467200366089526330933082585781132539710795410752309870640433330057987368633746291855477058849629003183334867595392 (-238185420909262632957/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p73_0 : ChartTree 25 7 :=
  .split 1 true
    (.split 1 false
      (.split 0 true
        (.split 0 false
          (.split 1 true
            (.split 1 false
              (.leaf leaf_adv320B1Span3p73_0_0)
              (.leaf leaf_adv320B1Span3p73_0_1))
            (.leaf leaf_adv320B1Span3p73_0_2))
          (.leaf leaf_adv320B1Span3p73_0_3))
        (.leaf leaf_adv320B1Span3p73_0_4))
      (.leaf leaf_adv320B1Span3p73_0_5))
    (.leaf leaf_adv320B1Span3p73_0_6)

private theorem support_adv320B1Span3p73_0 : ∀ j, ((model_adv320B1Span3p73_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p73_0_0_valid : leaf_adv320B1Span3p73_0_0.Valid model_adv320B1Span3p73_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span3p73_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_0_1_valid : leaf_adv320B1Span3p73_0_1.Valid model_adv320B1Span3p73_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p73_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_0_2_valid : leaf_adv320B1Span3p73_0_2.Valid model_adv320B1Span3p73_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p73_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_0_3_valid : leaf_adv320B1Span3p73_0_3.Valid model_adv320B1Span3p73_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p73_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_0_4_valid : leaf_adv320B1Span3p73_0_4.Valid model_adv320B1Span3p73_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p73_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_0_5_valid : leaf_adv320B1Span3p73_0_5.Valid model_adv320B1Span3p73_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p73_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_0_6_valid : leaf_adv320B1Span3p73_0_6.Valid model_adv320B1Span3p73_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p73_0_6 (by decide +kernel)

private theorem valid_adv320B1Span3p73_0 : tree_adv320B1Span3p73_0.Valid model_adv320B1Span3p73_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p73_0_0_valid,leaf_adv320B1Span3p73_0_1_valid⟩,leaf_adv320B1Span3p73_0_2_valid⟩,leaf_adv320B1Span3p73_0_3_valid⟩,leaf_adv320B1Span3p73_0_4_valid⟩,leaf_adv320B1Span3p73_0_5_valid⟩,leaf_adv320B1Span3p73_0_6_valid⟩

theorem middlePrimal_replay_adv320B1Span3p73_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p73_0.orders model_adv320B1Span3p73_0.signs := by
    simpa only [model_adv320B1Span3p73_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p73_0.orders model_adv320B1Span3p73_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p73_0.orders model_adv320B1Span3p73_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p73_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p73_0_0_valid
    · exact cap_adv320B1Span3p73_0_1_valid
    · exact cap_adv320B1Span3p73_0_2_valid
    · exact cap_adv320B1Span3p73_0_3_valid
    · exact cap_adv320B1Span3p73_0_4_valid
    · exact cap_adv320B1Span3p73_0_5_valid
    · exact cap_adv320B1Span3p73_0_6_valid
  have hExtra : model_adv320B1Span3p73_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p73_0.extra.bound := by
    simp only [model_adv320B1Span3p73_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p73_0.signs i (model_adv320B1Span3p73_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p73_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p73_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p73_0 valid_adv320B1Span3p73_0
private def cap_adv320B1Span3p73_1_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_1_7_valid : cap_adv320B1Span3p73_1_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_1_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_1_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_1_8_valid : cap_adv320B1Span3p73_1_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_1_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_1_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(22615737/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_1_9_valid : cap_adv320B1Span3p73_1_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_1_9) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p73_1 : ChartReplay 128 25 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 48108686966362474782803952081716110388229332983830301439787520895417533913169770505283044109673821699137261286204488135696951173083924968854643139987876151397914771947522721959438836944055085889677965567579418365486174513915013466713403010335715307198725131089859529585520727477147093587822499305326011352536293215333751307234409033627618960808286427722514971143768064811972915896385708106854257743248339365200313338117951403088865159501122653472762429541168997500554371140288532369101946838583182963122686697545139892276927424885216473910447262273106715642596713000769631571534031051619191715642652524083278983969767929887501034234116312454229753 j.val
  caps := ![cap_adv320B1Span3p73_0_0,cap_adv320B1Span3p73_0_1,cap_adv320B1Span3p73_0_3,cap_adv320B1Span3p73_0_4,cap_adv320B1Span3p73_0_5,cap_adv320B1Span3p73_0_6,cap_adv320B1Span3p73_0_2,cap_adv320B1Span3p73_1_7,cap_adv320B1Span3p73_1_8,cap_adv320B1Span3p73_1_9]
  extra := asRow 0 0

private def leaf_adv320B1Span3p73_1_0 : ReplayLeaf 25 10 := (decodeReplayLeaf 16 3547515033685604784259237069170112470452073535704112554694170081974091293122343537467646937087775232355501580075451423007921872840764053927435445900411110814859820501353448625980124444502834982573600347957988070748752754931850539675249137814720640 (-2042955690021277923/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_1_1 : ReplayLeaf 25 10 := (decodeReplayLeaf 16 3507508145247168886515090349509265325545267723952333592712649430034772334778158997784162575768294789455342777624976487474192124098179222941019950984254396301654002030294537976617421627174616531899368191425757134044304431220709420025014789579391104 (-2019916388919153053841/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_1_2 : ReplayLeaf 25 10 := (decodeReplayLeaf 16 3355634974065416058807548366339232725788867898756649800843514593640846381004366048941897931796890560574183954598344554712011331842174851584353233825925244013420194955532869203428294673969450599048830148069410009833543735730607876560496651276492928 (-966227569859212347/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_1_3 : ReplayLeaf 25 10 := (decodeReplayLeaf 16 3204943942864273640941401491585851270764603742921670668088789109371276414693509963375014904797126339145546142580942762120284811943113499941500407767972048222582005453422705644678927649807790472528523473613549184758905963738787659845064335523254400 (-461418658161336067461/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_1_4 : ReplayLeaf 25 10 := (decodeReplayLeaf 16 3039948848592692197800764698399721922487251196737222452949497050214514775889832832063384425712928179262566690520932332915619375941664818321104325742543395622706767142374985947718443547194780284450006417589585954588735866545279126725588537808773250 (-27354010871495487/7812500000000000:ℚ) true)
private def leaf_adv320B1Span3p73_1_5 : ReplayLeaf 25 10 := (decodeReplayLeaf 16 3241503337606253558092273262886609705112644103046603278992303615511180119940557398649320393716006479522249507033646309896772752701133977337394939329766733274185689465819148845752855656685697188335001484192427696151414867300495192497036854546735232 (-373345715384429823/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_1_6 : ReplayLeaf 25 10 := (decodeReplayLeaf 16 3430613227933551391226941339941757380692137618168027431474293405800602453924697957258774083377312414803262928748671207580789601499856699082459972398598573872275606767980449498014196071102172603522907790566896990523189189461070826552794975409479808 (-15434639640603177/3906250000000000:ℚ) true)
private def leaf_adv320B1Span3p73_1_7 : ReplayLeaf 25 10 := (decodeReplayLeaf 16 3239408435009348770944730170878245560502749164913381635782531168970964865096222597344619405265496968330962565116553983801230988189378018571137045087683918402340441100346062255369333616546278450114428894413558814638467348954832351813448634202218626 (-932761086167826747/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_1_8 : ReplayLeaf 25 10 := (decodeReplayLeaf 16 3364587460661773008185862666377004028407930426051899264959907119655699846039754298983907515102476157146205921763828893860841053036907882445314712976748129364339932758454053722064948094274748219438936905760439026331613230925817746092871146484273280 (-1937610761154818097/500000000000000000:ℚ) true)

private def tree_adv320B1Span3p73_1 : ChartTree 25 10 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 1 false
                  (.leaf leaf_adv320B1Span3p73_1_0)
                  (.leaf leaf_adv320B1Span3p73_1_1))
                (.leaf leaf_adv320B1Span3p73_1_2))
              (.leaf leaf_adv320B1Span3p73_1_3))
            (.leaf leaf_adv320B1Span3p73_1_4))
          (.leaf leaf_adv320B1Span3p73_1_5))
        (.leaf leaf_adv320B1Span3p73_1_6))
      (.leaf leaf_adv320B1Span3p73_1_7))
    (.leaf leaf_adv320B1Span3p73_1_8)

private theorem support_adv320B1Span3p73_1 : ∀ j, ((model_adv320B1Span3p73_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p73_1_0_valid : leaf_adv320B1Span3p73_1_0.Valid model_adv320B1Span3p73_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span3p73_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_1_1_valid : leaf_adv320B1Span3p73_1_1.Valid model_adv320B1Span3p73_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p73_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_1_2_valid : leaf_adv320B1Span3p73_1_2.Valid model_adv320B1Span3p73_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p73_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_1_3_valid : leaf_adv320B1Span3p73_1_3.Valid model_adv320B1Span3p73_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p73_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_1_4_valid : leaf_adv320B1Span3p73_1_4.Valid model_adv320B1Span3p73_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p73_1_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_1_5_valid : leaf_adv320B1Span3p73_1_5.Valid model_adv320B1Span3p73_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span3p73_1_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_1_6_valid : leaf_adv320B1Span3p73_1_6.Valid model_adv320B1Span3p73_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p73_1_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_1_7_valid : leaf_adv320B1Span3p73_1_7.Valid model_adv320B1Span3p73_1 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv320B1Span3p73_1_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_1_8_valid : leaf_adv320B1Span3p73_1_8.Valid model_adv320B1Span3p73_1 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv320B1Span3p73_1_8 (by decide +kernel)

private theorem valid_adv320B1Span3p73_1 : tree_adv320B1Span3p73_1.Valid model_adv320B1Span3p73_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p73_1_0_valid,leaf_adv320B1Span3p73_1_1_valid⟩,leaf_adv320B1Span3p73_1_2_valid⟩,leaf_adv320B1Span3p73_1_3_valid⟩,leaf_adv320B1Span3p73_1_4_valid⟩,leaf_adv320B1Span3p73_1_5_valid⟩,leaf_adv320B1Span3p73_1_6_valid⟩,leaf_adv320B1Span3p73_1_7_valid⟩,leaf_adv320B1Span3p73_1_8_valid⟩

theorem middlePrimal_replay_adv320B1Span3p73_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p73_1.orders model_adv320B1Span3p73_1.signs := by
    simpa only [model_adv320B1Span3p73_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p73_1.orders model_adv320B1Span3p73_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p73_1.orders model_adv320B1Span3p73_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p73_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p73_0_0_valid
    · exact cap_adv320B1Span3p73_0_1_valid
    · exact cap_adv320B1Span3p73_0_3_valid
    · exact cap_adv320B1Span3p73_0_4_valid
    · exact cap_adv320B1Span3p73_0_5_valid
    · exact cap_adv320B1Span3p73_0_6_valid
    · exact cap_adv320B1Span3p73_0_2_valid
    · exact cap_adv320B1Span3p73_1_7_valid
    · exact cap_adv320B1Span3p73_1_8_valid
    · exact cap_adv320B1Span3p73_1_9_valid
  have hExtra : model_adv320B1Span3p73_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p73_1.extra.bound := by
    simp only [model_adv320B1Span3p73_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p73_1.signs i (model_adv320B1Span3p73_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p73_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p73_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p73_1 valid_adv320B1Span3p73_1
private def cap_adv320B1Span3p73_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_1_valid : cap_adv320B1Span3p73_2_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_2_valid : cap_adv320B1Span3p73_2_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_2_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_3_valid : cap_adv320B1Span3p73_2_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_3) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(975542666151/1000000000000:ℚ),(672221/50000000:ℚ),(5568793/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_4_valid : cap_adv320B1Span3p73_2_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_2_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_5_valid : cap_adv320B1Span3p73_2_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_2_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9755426656957/10000000000000:ℚ),(5568793/50000000:ℚ),(1240213/20000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_7_valid : cap_adv320B1Span3p73_2_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_7) (p:=(13/4:ℚ)) (caps:=![⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_2_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(6246119/100000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_8_valid : cap_adv320B1Span3p73_2_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_8) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_2_14 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_14_valid : cap_adv320B1Span3p73_2_14.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_14) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_2_16 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_16_valid : cap_adv320B1Span3p73_2_16.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_16) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_2_18 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(39384187/100000000:ℚ),(14375117/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_18_valid : cap_adv320B1Span3p73_2_18.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_18) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_2_19 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(35111969/100000000:ℚ),(2500907/5000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_19_valid : cap_adv320B1Span3p73_2_19.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_19) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_2_20 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(14375117/50000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_20_valid : cap_adv320B1Span3p73_2_20.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_20) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p73_2_21 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(2500907/5000000:ℚ),(35111969/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p73_2_21_valid : cap_adv320B1Span3p73_2_21.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p73_2_21) (p:=(13/4:ℚ)) (caps:=![⟨(3925989249337/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(3925989249337/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p73_2 : ChartReplay 128 126 22 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 5083907808177757393748353990154228598099283691752642548027175261753460595579235524066216253028821512735244908742298890150073006408870918597091093939128580562068067762981545503089659214214917898142281417775928434411343396329674844344139411434239133837578318514535955929870367868448162378862474630717408554904511286642295416779586671593708059986911085985164169066602673957988129247300726603425240713482445224259939076858359228121057197342307973722608033963815339200091185615777810396513964679721823094912545253505834409261743329042958234205668519865739641883831426868574023306158020324142083370192648369221876944438729062110579362461090997633644333820991667946165289383472627561422391034183241419183129560392325689716913543148817052168417784316875395225793054619748007911644851384234919567259388472733428275180995893553231355095953690302638417152216324337309851181215725652983311664901754585138332412812715735744842052063689715062099310260993627059861165232569148669507615458810055851343355614104536374609209524580657183793214905672557247514970154965633118231427047294027226335265940570179417349324818628567864787029251511127014359367449987660840777922185519936874168135991598451852516786520309524524855842926848903026742387759866978335152031090730524896465223816657931711891457065966176106287679822103339003483558911229278449512547815782504023414268705362193324715153778015182702938419549675342805362102577325400811821311542796438272884155695266397032681866703295286649069437698143319864196350204588604267357517573294177159863161381330383518662128012613737858427516309719766859093814034068458480522484177708911587182795826951477276559407884381758079398859817111667135801748391777724223063376128714260036387341965979680812128927267166287922245873806993177839299654963944712012820241043507202440231560057677524847285922136493823514452533911983104708107431763138004038096327876524554282203086964835365984962221997016624910157618021786890129261055033248807224257357727496058681211124047833963713043761392416919400826218048516886224467548981208714385085229342942387335776678086578582551722729558472258865249093636242764465853896183361011177737388485086355659570459865396044548270756970426466871461458328671370821648723365252922753847762170881840902401503703092659615338678944917481785150379978093504790285743416516981658222943904391913058068539773297198417972337522993978926294122759975459901798846543544431010960042142570606431315532706794180965953668515859648839643465628191065648310980629381406675091064317886093622618455300269599234107147223273827957379908175043237824928926883654399403947719824788026534091601098210269060660637659331996275853444600578445859248712946800209895559855254001994988312405203226367627250296522095283575770624797697153428871256525479425924591338030140042705016631400319016358494648629480005560612304782192826394851585867408602346039574764235011973805288282043649766578339775906950788836867658458482823078328765696639335522010770001139744506771641513369196673948737852488091815985137411407623207889844892357903746517192762212197693656226091239260012265931146622243992533319744767745502703685193631756065815586596092039752641351104946167894058393231672239571711765213875689675833746116521822193246795203203897702716624786437151215230551730 j.val
  caps := ![cap_adv320B1Span3p73_0_1,cap_adv320B1Span3p73_2_1,cap_adv320B1Span3p73_2_2,cap_adv320B1Span3p73_2_3,cap_adv320B1Span3p73_2_4,cap_adv320B1Span3p73_2_5,cap_adv320B1Span3p73_0_3,cap_adv320B1Span3p73_2_7,cap_adv320B1Span3p73_2_8,cap_adv320B1Span3p73_0_0,cap_adv320B1Span3p73_0_4,cap_adv320B1Span3p73_1_7,cap_adv320B1Span3p73_1_8,cap_adv320B1Span3p73_0_5,cap_adv320B1Span3p73_2_14,cap_adv320B1Span3p73_0_6,cap_adv320B1Span3p73_2_16,cap_adv320B1Span3p73_1_9,cap_adv320B1Span3p73_2_18,cap_adv320B1Span3p73_2_19,cap_adv320B1Span3p73_2_20,cap_adv320B1Span3p73_2_21]
  extra := asRow 0 0

private def leaf_adv320B1Span3p73_2_0 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3547017875906383821322095615937706064386910125879033706416263549093543054946278234146464446160348479360678006457249231114340582273422621378345063793884599648215386883245701086438675015882829251068403370373709873475305008046493296024616247917252864 (-2042669386684043223519/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_1 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3535930452579593551145431209768557437170915721107064925178890201948091644545855437979459106210406930158544035384036584239001829432673838827861201141788961144110187595904225420131364177733372081504770188164130649192953664584093269003403230079742080 (-509071084574667477/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_2 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3541978055153970413646588622913092713107840729060876900838579804128684407006779102305468383879323714472675268016866407471259833834372060228712700923191403481777664125705053044487002287458822243106577410561204810965959530367795013863359426655535232 (-1019883518064033980919/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_3 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3439666047309577505878890380702479207227373483386064621693944875678564645879821510895443415366657872085900372136400622737999904044781607309345672801309754231342617426491117795649080715527274835600665985560966296107170530312370146389185140267802754 (-49521180482110683/12500000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_4 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3460175010372988432275122747071219566864061259851486888395792235042664196203105385686755219929728977846836818633682974739223030497509838279096653280684367080649139871352042300935430300429619373659531534984165944153499290198263630092749049462820992 (-99632900695807071/25000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_5 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3515285915238358224195849407358631240010240427407172940959518337891149899876571607962530637238541971985679638202427128560303103430780156423790274338370310201551585636511180246117604259958705652832493140001365275100575759798632665867186830257676416 (-2024395488856850649/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_6 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3470267180451808895311894594726315057697283812190009053254095213447844314961144107074375210228638289527853727661290394358023065540036465381657399857014757540980586774636797070694013540010655885874924761587719600965744993695656673698296510706040960 (-999234965527042329/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_7 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3491479202286986553317357163437853205879643501151541375049164187589703498304959938992159680806473398660745233120126224318003367279229858668945088052268006184257213872129411069203798848726155321098993908575065163818386441860023395965364598749749376 (-1005342793249386159/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_8 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3494006379757047545766197196017545968788196192392166197379060752801768601808113467171446308172053729455928527697253623419315089915223579267951630788045676682512963503342731546097716179636590049796088716310452551693941767020560704923680968341160201 (-40242818915645091/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_9 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3331775021186306569496261836443192128943255254389091278147129148089723293797105584751902543386237219293224006985472436520927272280092082235624199207580080704653980870800073228438880313661796392425515958798568499131636852453520384556041931682304130 (-1918714607121991791/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_10 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3442612476187106830736389809154409041657510510780550110774747234118791656820433592939113764575153621380527934161820996443913269851276673384446935513522238301786609481786729759204051029875555291224973028493815429361990443796787120635592879292776716 (-123909004497519423/31250000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_11 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3472871534979544954754127915129594303123605511344503792509818044412213819428821691138100256028669651756061494145344818983399757700604728550182107149578840205646735656788370858694469166004705333995843523338530900724669674567132719885338286307377420 (-399993947748963537/100000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_12 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3460228120066069077324794442007643601118662861208416366581881774022675647023724744006275753359451606803265804346688357753852907127808445974279898661382295159892583550947575659136406907988411690109452867271431703783798038261412567949125433176588556 (-124543039405184727/31250000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_13 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3469086525146287192300708482497788356523559210101415301815621447418642506562731163237078331660997976509272014087722833459402384874560029978668300225181475233189942229667981904390020185593165107719675186858833312787989107402344959236140803585527936 (-1997790000696885579/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_14 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3411712897305141370868040844500611292958380074935049794581803519199618604115461923360196141950412850611220724829803524842171776074109146552838303681351515203516560803153878870742076684877330064748288245214084657217974545671415990526339098133889296 (-245593683059309343/62500000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_15 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3387033846574974993913733651169269316502920360530793166842153686230570897284805109831516461822286213379525686143834289510260926227629110655992917137425307292999586747047412376792835072314866858180018248192906705596882408942650019106948181774434576 (-243817152501665239029/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_16 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3479823434917518370089879975863683236199552060891735784540907656674623177850849912511145808796334460013371255239683778565638357226501340276422353387517484733007175973750505601851637244456440295415701597630080109191864689055682460596934366472667404 (-2003973226983229311/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_17 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3448792579501405566628220838213172587304629844348892329072254670203381363658020362566286315590773941105340117072903663432078005719653958716067819163460338569482761380990127628466437380167556357021336477515086845591572754421308872098584362288906505 (-993051533427130434897/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_18 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3430268236327444170647381387688769759982061632776470776429197449257868310103610876461096932172299081249725059462768681071224966649316747099296609300546631139434668197803537454614600647660970197498753457505459311115261996164273428376007995438669953 (-24692940141638466657/6250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_19 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3475230032521999823647997992675921463414703505935992459566301228760092839206641789736177169573948322988131938240652143946586068300238921814141061044638126942484269479449054267848770988641321008964506569988060893421806977780518037768063598489067793 (-250165996412324889459/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_20 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3452244136519156466003416559827982666004675383117564731991903122435337959625152708273596196000103538023084721704203170207968239531019856759767478324036630260890059635967724587879426789846046179755308918927133744815440638350971339981744583819505795 (-994045370251428135081/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_21 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 2988082896485379717443382084675466532219882677503828877581395103649352337174657885943005068626930047111351162129262114990605320548983657339800699770818218679818925022635749783966005417489896015937829288167054763579118621821157786322727869438484752 (-1009210661704804816173/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_22 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 2438165989833943504717703248885922765347771827822136091946342681828201077692436589843907479009786796494758830858443699107301018754482130042792671628700725291215816976032061418396864677200885345977596087387136476754143526501838229277647330303246608 (-506995477983558848739/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_23 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 3105317894583626372268053694577817662811041154146359028602133505639952436024247930938377759930065144344110606104638041115931079726400607954357961492712397219763327202229083106388638580608282332636628390690260909068327872621269402442921455610573072 (-2024356116605142603897/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_24 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 2797337910040801350782089900024258440866202463272258290412769137572161507744601512954673059398647431925067688692796436605834519596644573097176733429128679340027071088975708665038762767216818407910546263821642241731649906750049421362738224491081857 (-126132184205552265633/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_25 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 2147257919477556845909086098925464860654366814487659340955796369397850764022170379950212678645076768933441027871622001642382594112786818465066224890957197859022561940909774566413585956852818689941845637662475540729855085942130534763758714953629973 (-2017540292544669744759/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_26 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 2217122874199858961410385599927030888442902770505365079400406454409639184862498363789693784788754286223728364594264556619270313128061211576372349766800456701549780096905118557183428013444497991351286470796914981538884830021066319587727800861847824 (-50819377949080729053/12500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_2_27 : ReplayLeaf 126 22 := (decodeReplayLeaf 16 2217122874199858961410385599927030888442902770505365079400406454409639184862498363789693784788754286223728364594264556619270308251279367330454615982198537933383706619985006424873486543455057143588065483951203969754389130198543909870566464961507600 (-63524221684877963019/15625000000000000000:ℚ) true)

private def tree_adv320B1Span3p73_2 : ChartTree 126 22 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 1 true
                (.split 2 false
                  (.split 0 false
                    (.split 1 false
                      (.split 2 true
                        (.split 0 true
                          (.split 1 false
                            (.split 1 true
                              (.leaf leaf_adv320B1Span3p73_2_0)
                              (.leaf leaf_adv320B1Span3p73_2_1))
                            (.leaf leaf_adv320B1Span3p73_2_2))
                          (.leaf leaf_adv320B1Span3p73_2_3))
                        (.leaf leaf_adv320B1Span3p73_2_4))
                      (.leaf leaf_adv320B1Span3p73_2_5))
                    (.leaf leaf_adv320B1Span3p73_2_6))
                  (.leaf leaf_adv320B1Span3p73_2_7))
                (.leaf leaf_adv320B1Span3p73_2_8))
              (.leaf leaf_adv320B1Span3p73_2_9))
            (.leaf leaf_adv320B1Span3p73_2_10))
          (.leaf leaf_adv320B1Span3p73_2_11))
        (.leaf leaf_adv320B1Span3p73_2_12))
      (.split 0 true
        (.leaf leaf_adv320B1Span3p73_2_13)
        (.split 2 true
          (.leaf leaf_adv320B1Span3p73_2_14)
          (.leaf leaf_adv320B1Span3p73_2_15))))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_adv320B1Span3p73_2_16)
        (.split 0 true
          (.leaf leaf_adv320B1Span3p73_2_17)
          (.leaf leaf_adv320B1Span3p73_2_18)))
      (.split 2 true
        (.leaf leaf_adv320B1Span3p73_2_19)
        (.split 0 true
          (.leaf leaf_adv320B1Span3p73_2_20)
          (.split 1 true
            (.split 1 false
              (.split 2 true
                (.leaf leaf_adv320B1Span3p73_2_21)
                (.leaf leaf_adv320B1Span3p73_2_22))
              (.split 2 false
                (.leaf leaf_adv320B1Span3p73_2_23)
                (.split 0 false
                  (.leaf leaf_adv320B1Span3p73_2_24)
                  (.leaf leaf_adv320B1Span3p73_2_25))))
            (.split 1 false
              (.leaf leaf_adv320B1Span3p73_2_26)
              (.leaf leaf_adv320B1Span3p73_2_27))))))

private theorem support_adv320B1Span3p73_2 : ∀ j, ((model_adv320B1Span3p73_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p73_2_0_valid : leaf_adv320B1Span3p73_2_0.Valid model_adv320B1Span3p73_2 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_adv320B1Span3p73_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_1_valid : leaf_adv320B1Span3p73_2_1.Valid model_adv320B1Span3p73_2 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p73_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_2_valid : leaf_adv320B1Span3p73_2_2.Valid model_adv320B1Span3p73_2 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p73_2_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_3_valid : leaf_adv320B1Span3p73_2_3.Valid model_adv320B1Span3p73_2 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p73_2_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_4_valid : leaf_adv320B1Span3p73_2_4.Valid model_adv320B1Span3p73_2 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span3p73_2_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_5_valid : leaf_adv320B1Span3p73_2_5.Valid model_adv320B1Span3p73_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p73_2_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_6_valid : leaf_adv320B1Span3p73_2_6.Valid model_adv320B1Span3p73_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_adv320B1Span3p73_2_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_7_valid : leaf_adv320B1Span3p73_2_7.Valid model_adv320B1Span3p73_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B1Span3p73_2_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_8_valid : leaf_adv320B1Span3p73_2_8.Valid model_adv320B1Span3p73_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p73_2_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_9_valid : leaf_adv320B1Span3p73_2_9.Valid model_adv320B1Span3p73_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p73_2_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_10_valid : leaf_adv320B1Span3p73_2_10.Valid model_adv320B1Span3p73_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span3p73_2_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_11_valid : leaf_adv320B1Span3p73_2_11.Valid model_adv320B1Span3p73_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B1Span3p73_2_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_12_valid : leaf_adv320B1Span3p73_2_12.Valid model_adv320B1Span3p73_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p73_2_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_13_valid : leaf_adv320B1Span3p73_2_13.Valid model_adv320B1Span3p73_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv320B1Span3p73_2_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_14_valid : leaf_adv320B1Span3p73_2_14.Valid model_adv320B1Span3p73_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv320B1Span3p73_2_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_15_valid : leaf_adv320B1Span3p73_2_15.Valid model_adv320B1Span3p73_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv320B1Span3p73_2_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_16_valid : leaf_adv320B1Span3p73_2_16.Valid model_adv320B1Span3p73_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_adv320B1Span3p73_2_16 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_17_valid : leaf_adv320B1Span3p73_2_17.Valid model_adv320B1Span3p73_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_adv320B1Span3p73_2_17 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_18_valid : leaf_adv320B1Span3p73_2_18.Valid model_adv320B1Span3p73_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv320B1Span3p73_2_18 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_19_valid : leaf_adv320B1Span3p73_2_19.Valid model_adv320B1Span3p73_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv320B1Span3p73_2_19 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_20_valid : leaf_adv320B1Span3p73_2_20.Valid model_adv320B1Span3p73_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_adv320B1Span3p73_2_20 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_21_valid : leaf_adv320B1Span3p73_2_21.Valid model_adv320B1Span3p73_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 2 true false) leaf_adv320B1Span3p73_2_21 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_22_valid : leaf_adv320B1Span3p73_2_22.Valid model_adv320B1Span3p73_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv320B1Span3p73_2_22 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_23_valid : leaf_adv320B1Span3p73_2_23.Valid model_adv320B1Span3p73_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B1Span3p73_2_23 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_24_valid : leaf_adv320B1Span3p73_2_24.Valid model_adv320B1Span3p73_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_adv320B1Span3p73_2_24 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_25_valid : leaf_adv320B1Span3p73_2_25.Valid model_adv320B1Span3p73_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_adv320B1Span3p73_2_25 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_26_valid : leaf_adv320B1Span3p73_2_26.Valid model_adv320B1Span3p73_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_adv320B1Span3p73_2_26 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_2_27_valid : leaf_adv320B1Span3p73_2_27.Valid model_adv320B1Span3p73_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true).bisect 1 false true) leaf_adv320B1Span3p73_2_27 (by decide +kernel)

private theorem valid_adv320B1Span3p73_2 : tree_adv320B1Span3p73_2.Valid model_adv320B1Span3p73_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p73_2_0_valid,leaf_adv320B1Span3p73_2_1_valid⟩,leaf_adv320B1Span3p73_2_2_valid⟩,leaf_adv320B1Span3p73_2_3_valid⟩,leaf_adv320B1Span3p73_2_4_valid⟩,leaf_adv320B1Span3p73_2_5_valid⟩,leaf_adv320B1Span3p73_2_6_valid⟩,leaf_adv320B1Span3p73_2_7_valid⟩,leaf_adv320B1Span3p73_2_8_valid⟩,leaf_adv320B1Span3p73_2_9_valid⟩,leaf_adv320B1Span3p73_2_10_valid⟩,leaf_adv320B1Span3p73_2_11_valid⟩,leaf_adv320B1Span3p73_2_12_valid⟩,⟨leaf_adv320B1Span3p73_2_13_valid,⟨leaf_adv320B1Span3p73_2_14_valid,leaf_adv320B1Span3p73_2_15_valid⟩⟩⟩,⟨⟨leaf_adv320B1Span3p73_2_16_valid,⟨leaf_adv320B1Span3p73_2_17_valid,leaf_adv320B1Span3p73_2_18_valid⟩⟩,⟨leaf_adv320B1Span3p73_2_19_valid,⟨leaf_adv320B1Span3p73_2_20_valid,⟨⟨⟨leaf_adv320B1Span3p73_2_21_valid,leaf_adv320B1Span3p73_2_22_valid⟩,⟨leaf_adv320B1Span3p73_2_23_valid,⟨leaf_adv320B1Span3p73_2_24_valid,leaf_adv320B1Span3p73_2_25_valid⟩⟩⟩,⟨leaf_adv320B1Span3p73_2_26_valid,leaf_adv320B1Span3p73_2_27_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p73_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p73_2.orders model_adv320B1Span3p73_2.signs := by
    simpa only [model_adv320B1Span3p73_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p73_2.orders model_adv320B1Span3p73_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p73_2.orders model_adv320B1Span3p73_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p73_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p73_0_1_valid
    · exact cap_adv320B1Span3p73_2_1_valid
    · exact cap_adv320B1Span3p73_2_2_valid
    · exact cap_adv320B1Span3p73_2_3_valid
    · exact cap_adv320B1Span3p73_2_4_valid
    · exact cap_adv320B1Span3p73_2_5_valid
    · exact cap_adv320B1Span3p73_0_3_valid
    · exact cap_adv320B1Span3p73_2_7_valid
    · exact cap_adv320B1Span3p73_2_8_valid
    · exact cap_adv320B1Span3p73_0_0_valid
    · exact cap_adv320B1Span3p73_0_4_valid
    · exact cap_adv320B1Span3p73_1_7_valid
    · exact cap_adv320B1Span3p73_1_8_valid
    · exact cap_adv320B1Span3p73_0_5_valid
    · exact cap_adv320B1Span3p73_2_14_valid
    · exact cap_adv320B1Span3p73_0_6_valid
    · exact cap_adv320B1Span3p73_2_16_valid
    · exact cap_adv320B1Span3p73_1_9_valid
    · exact cap_adv320B1Span3p73_2_18_valid
    · exact cap_adv320B1Span3p73_2_19_valid
    · exact cap_adv320B1Span3p73_2_20_valid
    · exact cap_adv320B1Span3p73_2_21_valid
  have hExtra : model_adv320B1Span3p73_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p73_2.extra.bound := by
    simp only [model_adv320B1Span3p73_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p73_2.signs i (model_adv320B1Span3p73_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p73_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p73_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p73_2 valid_adv320B1Span3p73_2
private def model_adv320B1Span3p73_3 : ChartReplay 128 51 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 577703286249070173644024631896357418148084290373292596176209628330738502742929281932451878980081602157082488169224802437419187185845540176193061227729986491254428984354668698190578522884418460674710592522039249963171515563910295203828007543237958836276304415012850047199095364990559902821788684457405419041331027987113814876546792940183371120523626345062049777665374171008583058024825730755544401241740568348137313659244221623138372346096401888062798220509738860203866140108003283466851722770705343088179344969353191925901854452320769766912448887243797964581400028774389239812733362197805971292474462323926756665702756487053676260340708572047260122016144835938388099838772741040350377198281289676270378085693334170496722829524669432934407834537390825049703399936131806127177136546976151157666231407063922020438671266907336870851722234443118696711012162150040356640879372827741382238868371397925751971592018243885793034705942178626898615094628427968207427140638119763471979527184446891331427834442701239997371626178145645856083508830433153615910860615172274368710929115516428653182333439932511507079724471945786705786239780279871015091280879081118182385196156318426327811341830493563038152027457444012408057043058820338556954301418404625812528190595793080998879158960487410225384303165096157330998618879055669585441335100 j.val
  caps := ![cap_adv320B1Span3p73_0_1,cap_adv320B1Span3p73_2_1,cap_adv320B1Span3p73_0_0,cap_adv320B1Span3p73_2_2,cap_adv320B1Span3p73_2_3,cap_adv320B1Span3p73_2_4,cap_adv320B1Span3p73_2_7,cap_adv320B1Span3p73_0_5,cap_adv320B1Span3p73_0_6,cap_adv320B1Span3p73_1_7,cap_adv320B1Span3p73_0_2,cap_adv320B1Span3p73_1_8,cap_adv320B1Span3p73_1_9]
  extra := asRow 0 0

private def leaf_adv320B1Span3p73_3_0 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3547036395274593751147696222430206696901156062739048724810338190802483644018144813768753502558588751796673178289067177270333628979268820913977452270899970152352592680714867345483320976320078705674712112136364122594318142751665147503188355203977344 (-1021340017932285299457/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_3_1 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3534157516101457131617756454769325383806313506809944572050967811849014848500792075610547613251358367348897966149393635195407684836124243959744250296188478365210861541868076237401839429231485058641016475780455524662350526838795701406499587710406784 (-20352632919706653/5000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_3_2 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3542715626109813285185893719209205794439181144656893002966898005667290214127740971500624203747593351344438390523204763646673372495043063203225729647279587012350866142581908526440598433901106318509407555946218985777452784490567274756359135846809730 (-2040191802293058051/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_3_3 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3443369295825238662111697024104695193456132421312830342644397579044277351843904871111453043931123943580057329257296209029896602681721479199956003319845780206734817684497321452993136041425829491867459754718036168818036552101092957890748439107391618 (-495744977881965783/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_3_4 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3461834903168942665138662927233946489278647008768889092268664783096355198999745303751487363334833568415567056441643501966892838605764200950879304678214528339614228538587727522261229336861759928497526768350200113476181464541638955292132527051079808 (-249201737108920715811/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_3_5 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3477906641237379418117411970158562504970681149001301983834215554755390929358337579254355967707165075601669728355808900825398119792433209472775046905467483416380777169813759534384065184234408984868746218419903698068639398545146828729035974302478594 (-250358669008522322553/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_3_6 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3520659866026494105950421245931254733958702912959341493582487675114199201053561172429082246064763323335252106976929707879187856846213649187597573326297857224093816483350554542369383195099959126048117722351982672916347357571144212432794045615239426 (-126718140744098090463/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_3_7 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3290500610926201955696547404517605210575711945686395279314814658723765966730286898081490679953743396087351859320154260803266000229743875529931052761111646816184487722985327797531016161972695644143028763916769227357588406090881361258937560592515330 (-37898906373055077/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_3_8 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3005722086790308400973165399961411886400535997267448538284748530235297056630944373510412364224571402261677280956724322163076600178081283493225503457937458140153644573103995321206609434880797027260329897753640025657864391524924810915280292239606018 (-1730946050972206803/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_3_9 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3294109439315615634453638279743144579241484716074844120419254322433205056191623695128895936035387616580223858181369488703396086355275465332065401723944354387424933256641870099561906634984079131430918688776768118336999777194417224134460509776699522 (-1897023549306656097/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_3_10 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3465205740746351198145183406564625285693803706618846332812876494546166349264122853797376541030460244540544765503228634685336486372508890906764266290041100653723735418236450354995124106303164306104511156697959965678790947878956676709937776035070219 (-39911102329507911/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_3_11 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3435447642585114402227928625756124627084716250970651104176178348753100458498651702943502743486462954767299364385010287960355662839726226816505212373080917157603907941693558728544466415838598211227489969421280351619311026631845338285307131612950795 (-989208973977327866529/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p73_3_12 : ReplayLeaf 51 13 := (decodeReplayLeaf 16 3480991457461321525389601964853193072147371223555497309239191881701763657733458162794859247165005018611013230368759214598618424722061751296571698363445106109704291888829197311896439727014193081573580523251351111516885631351373663403242759932530816 (-20046458888704173/5000000000000000:ℚ) true)

private def tree_adv320B1Span3p73_3 : ChartTree 51 13 :=
  .split 0 false
    (.split 1 true
      (.split 1 false
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.split 1 true
                  (.split 0 false
                    (.split 0 true
                      (.split 1 false
                        (.split 1 true
                          (.leaf leaf_adv320B1Span3p73_3_0)
                          (.leaf leaf_adv320B1Span3p73_3_1))
                        (.leaf leaf_adv320B1Span3p73_3_2))
                      (.leaf leaf_adv320B1Span3p73_3_3))
                    (.leaf leaf_adv320B1Span3p73_3_4))
                  (.leaf leaf_adv320B1Span3p73_3_5))
                (.leaf leaf_adv320B1Span3p73_3_6))
              (.leaf leaf_adv320B1Span3p73_3_7))
            (.leaf leaf_adv320B1Span3p73_3_8))
          (.leaf leaf_adv320B1Span3p73_3_9))
        (.leaf leaf_adv320B1Span3p73_3_10))
      (.leaf leaf_adv320B1Span3p73_3_11))
    (.leaf leaf_adv320B1Span3p73_3_12)

private theorem support_adv320B1Span3p73_3 : ∀ j, ((model_adv320B1Span3p73_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p73_3_0_valid : leaf_adv320B1Span3p73_3_0.Valid model_adv320B1Span3p73_3 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_adv320B1Span3p73_3_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_3_1_valid : leaf_adv320B1Span3p73_3_1.Valid model_adv320B1Span3p73_3 (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p73_3_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_3_2_valid : leaf_adv320B1Span3p73_3_2.Valid model_adv320B1Span3p73_3 ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B1Span3p73_3_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_3_3_valid : leaf_adv320B1Span3p73_3_3.Valid model_adv320B1Span3p73_3 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv320B1Span3p73_3_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_3_4_valid : leaf_adv320B1Span3p73_3_4.Valid model_adv320B1Span3p73_3 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B1Span3p73_3_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_3_5_valid : leaf_adv320B1Span3p73_3_5.Valid model_adv320B1Span3p73_3 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_adv320B1Span3p73_3_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_3_6_valid : leaf_adv320B1Span3p73_3_6.Valid model_adv320B1Span3p73_3 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B1Span3p73_3_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_3_7_valid : leaf_adv320B1Span3p73_3_7.Valid model_adv320B1Span3p73_3 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B1Span3p73_3_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_3_8_valid : leaf_adv320B1Span3p73_3_8.Valid model_adv320B1Span3p73_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span3p73_3_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_3_9_valid : leaf_adv320B1Span3p73_3_9.Valid model_adv320B1Span3p73_3 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B1Span3p73_3_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_3_10_valid : leaf_adv320B1Span3p73_3_10.Valid model_adv320B1Span3p73_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p73_3_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_3_11_valid : leaf_adv320B1Span3p73_3_11.Valid model_adv320B1Span3p73_3 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p73_3_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p73_3_12_valid : leaf_adv320B1Span3p73_3_12.Valid model_adv320B1Span3p73_3 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p73_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_adv320B1Span3p73_3_12 (by decide +kernel)

private theorem valid_adv320B1Span3p73_3 : tree_adv320B1Span3p73_3.Valid model_adv320B1Span3p73_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B1Span3p73_3_0_valid,leaf_adv320B1Span3p73_3_1_valid⟩,leaf_adv320B1Span3p73_3_2_valid⟩,leaf_adv320B1Span3p73_3_3_valid⟩,leaf_adv320B1Span3p73_3_4_valid⟩,leaf_adv320B1Span3p73_3_5_valid⟩,leaf_adv320B1Span3p73_3_6_valid⟩,leaf_adv320B1Span3p73_3_7_valid⟩,leaf_adv320B1Span3p73_3_8_valid⟩,leaf_adv320B1Span3p73_3_9_valid⟩,leaf_adv320B1Span3p73_3_10_valid⟩,leaf_adv320B1Span3p73_3_11_valid⟩,leaf_adv320B1Span3p73_3_12_valid⟩

theorem middlePrimal_replay_adv320B1Span3p73_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p73_3.orders model_adv320B1Span3p73_3.signs := by
    simpa only [model_adv320B1Span3p73_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p73_3.orders model_adv320B1Span3p73_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p73_3.orders model_adv320B1Span3p73_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p73_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p73_0_1_valid
    · exact cap_adv320B1Span3p73_2_1_valid
    · exact cap_adv320B1Span3p73_0_0_valid
    · exact cap_adv320B1Span3p73_2_2_valid
    · exact cap_adv320B1Span3p73_2_3_valid
    · exact cap_adv320B1Span3p73_2_4_valid
    · exact cap_adv320B1Span3p73_2_7_valid
    · exact cap_adv320B1Span3p73_0_5_valid
    · exact cap_adv320B1Span3p73_0_6_valid
    · exact cap_adv320B1Span3p73_1_7_valid
    · exact cap_adv320B1Span3p73_0_2_valid
    · exact cap_adv320B1Span3p73_1_8_valid
    · exact cap_adv320B1Span3p73_1_9_valid
  have hExtra : model_adv320B1Span3p73_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p73_3.extra.bound := by
    simp only [model_adv320B1Span3p73_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p73_3.signs i (model_adv320B1Span3p73_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p73_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p73_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p73_3 valid_adv320B1Span3p73_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,true,true]],![![true,true,true],![true,false,true],![false,true,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p73_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p73_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p73_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p73_3 p ha hb X h

#print axioms solution
