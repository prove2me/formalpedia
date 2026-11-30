-- Prove2me | solution 1 for Hlawka320.advB1Span10p0Region2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:45:39.394162+00:00
-- url     : https://prove2.me/submissions/e437c905-1122-4c65-9ed2-e1893f76d3e8

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span10N128 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLower320B1Span10N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B1Span10N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span10N128 : supportGridAdverse375BLower320B1Span10N128.Valid (33/23:ℚ) (33/23:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (263/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1173593981437/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1620738521469/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6173593981437/5000000000000 : ℝ) ^ (263/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6173593981437/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(263/80:ℚ)) ⟨6173593981437, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13967926484343/10000000000000 : ℝ) ^ (263/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13967926484343/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(263/80:ℚ)) ⟨13967926484343, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (263/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(408340481/341900000:ℚ),(382364577/170950000:ℚ),(71317/100000:ℚ),(1173593981437/5000000000000:ℚ),(1620738521469/10000000000000:ℚ)⟩
private def cap_Hlawka320_advB1Span10p0Region2Part0_0 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4127436031437/5000000000000:ℚ),(40923159/100000000:ℚ),(5643019/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span10p0Region2Part0_0_valid : cap_Hlawka320_advB1Span10p0Region2Part0_0.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span10p0Region2Part0_0) (p:=(263/80:ℚ)) (caps:=![⟨(1024150754429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1024150754429/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span10p0Region2Part0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000001137/10000000000000:ℚ),(30103/500000:ℚ),(30103/500000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span10p0Region2Part0_1_valid : cap_Hlawka320_advB1Span10p0Region2Part0_1.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span10p0Region2Part0_1) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(1024150754429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1024150754429/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span10p0Region2Part0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4127436031437/5000000000000:ℚ),(5643019/100000000:ℚ),(40923159/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span10p0Region2Part0_2_valid : cap_Hlawka320_advB1Span10p0Region2Part0_2.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span10p0Region2Part0_2) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1024150754429/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(1024150754429/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span10p0Region2Part0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000001137/10000000000000:ℚ),(586797/2500000:ℚ),(30103/500000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span10p0Region2Part0_3_valid : cap_Hlawka320_advB1Span10p0Region2Part0_3.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span10p0Region2Part0_3) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span10p0Region2Part0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000001137/10000000000000:ℚ),(30103/500000:ℚ),(586797/2500000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span10p0Region2Part0_4_valid : cap_Hlawka320_advB1Span10p0Region2Part0_4.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span10p0Region2Part0_4) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1024150754429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1024150754429/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span10p0Region2Part0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4127436031437/5000000000000:ℚ),(22351527/100000000:ℚ),(40923159/100000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span10p0Region2Part0_5_valid : cap_Hlawka320_advB1Span10p0Region2Part0_5.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span10p0Region2Part0_5) (p:=(263/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span10p0Region2Part0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6677177437809/10000000000000:ℚ),(7812007/20000000:ℚ),(7812007/20000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span10p0Region2Part0_6_valid : cap_Hlawka320_advB1Span10p0Region2Part0_6.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span10p0Region2Part0_6) (p:=(263/80:ℚ)) (caps:=![⟨(1024150754429/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(1024150754429/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span10p0Region2Part0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(721356049083/1000000000000:ℚ),(14166187/50000000:ℚ),(7812007/20000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span10p0Region2Part0_7_valid : cap_Hlawka320_advB1Span10p0Region2Part0_7.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span10p0Region2Part0_7) (p:=(263/80:ℚ)) (caps:=![⟨(1024150754429/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(1024150754429/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3883863011327/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(3883863011327/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka320_advB1Span10p0Region2Part0_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1454212917937/2500000000000:ℚ),(9957539/20000000:ℚ),(3481123/10000000:ℚ)⟩⟩

private theorem cap_Hlawka320_advB1Span10p0Region2Part0_8_valid : cap_Hlawka320_advB1Span10p0Region2Part0_8.Valid (263/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka320_advB1Span10p0Region2Part0_8) (p:=(263/80:ℚ)) (caps:=![⟨(3883863011327/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(3883863011327/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1024150754429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka320_advB1Span10p0Region2Part0 : ChartReplay 128 82 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span10N128 (by decide) (33/23:ℚ) 30986271118209652816905410715144407188589178446768634197029796310871323598578644995512619923082981276693097008589991868328440194794690789452857514912672453831453456208176935116655446501717858288477328026144233354897462703296766487587885871735741510343876852247803760091876556029763136695308792496551115783468409016144691918099371812557842190626567922735525004411932162914508652564407710201029200921933830280553589580787939864345847349932831641803472901311856853159140262962210792201012833453165118525604903504009051039043920576442423986524188716983236938446580691393319470065625583390617481598530215733339805796074392556882947865218568835787066021946141683466237190504150670732153695543862273724311594112200806755042983069096967566407818425421472398288063628615931577789814645645616721796181259858817778398510976800129216845561105106319346301414399618187707552726574648606201044810571121038369637813055019967922419312508934682124118993008723395251255884910668939047959210335858811727369888267706799803937988200776408758928917258239370358662653946127988586731133547940999504145050016458740822114098046084740009848758055287516416694334769538499524994206424031508382684493303647243095425240230669902666783644786553660067742686971806008649036464307510797563751343733799187125588981759957860783617413909801634567079677991668602151614100335961356646123804858044975952064806118371617426781927247877427526871680948089689630599580726646567559272564230622903175601849099360752731719217387315553610868104991241672358017839445070719766061009222984496014821100341312936998351799634371917992336311033350092565449859949017203265874261506635310685452889515974142353265672022508951787700807491559253693826004523262179225602611327513943149844252531352873362466302061958763377060601693702347153701257838753492313049779850596897014465886946878377314855218184901966341684480946838651703420639517566653301738589389280331278722728508133554708305689444888568078701875298992648626248108290027756840358792086063630142915639950790248698046362418871553819342372070155579148854963337682885380335567736704664101406368885313193978540767119215057356181266 j.val
  caps := ![cap_Hlawka320_advB1Span10p0Region2Part0_0,cap_Hlawka320_advB1Span10p0Region2Part0_1,cap_Hlawka320_advB1Span10p0Region2Part0_2,cap_Hlawka320_advB1Span10p0Region2Part0_3,cap_Hlawka320_advB1Span10p0Region2Part0_4,cap_Hlawka320_advB1Span10p0Region2Part0_5,cap_Hlawka320_advB1Span10p0Region2Part0_6,cap_Hlawka320_advB1Span10p0Region2Part0_7,cap_Hlawka320_advB1Span10p0Region2Part0_8]
  extra := asRow 0 0

private def leaf_Hlawka320_advB1Span10p0Region2Part0_0 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3598833869999312924458896957874707717584995097442456734995240190964052178940593864169012515547757803580779030399984261796835426939183985847249501300417975417072741428202921666860158594514751277874487668777718884326498469439213169404568007310651648 (-7085909567304206037634893/1709500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span10p0Region2Part0_1 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3559751751812536871162332600516733978377043502450251448202542591991967511726186466387840582881505457177170203209155836233110565539211591006020880757482116051860669839843752168587157298317580816246854525629099835047906442114152381557584400390107392 (-1401791820831960636956253/341900000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span10p0Region2Part0_2 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3496380505458329639952497987629438960866672460498753706408189953686860732777542478957362796116166273978892102568176160121418057162161670415905797361379140574775023633555856363217929484402399162214347249710830415361495976931981686906815591847927939 (-3442092231278163670861593/854750000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span10p0Region2Part0_3 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3533706409296914548981208819823713370337750626455721195747435144239249334222933976237475470902890580937026469892062499675957323052286708299748492322959255689046307822312484726830026629975958135965615298396743011363154260534476278733451460929585283 (-8858412504852016623/2136875000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span10p0Region2Part0_4 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3587033880770802209012926854680275870626914796049188798136907923158962241337943171243171699644359228900450644659515032672804785803879160202205699976221224213764678994945406154910670272952828670705224373143276371094179520107097342770369231503040774 (-7062676101652148465942241/1709500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span10p0Region2Part0_5 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 2995128799798698325114054552513972595444021513711312305495312728415343786693315772852300440851537337733726893888077916608255050748068084931146705319116348503203691011613485635080821900108294770990735772903406761185844725356234623729432413746536577 (-3540226285753068448944483/854750000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span10p0Region2Part0_6 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 1262311680750758991519478475485893616163579060182016853777525891851745463949814111956422842713718167278124057052343672170187044096725641579194785365192211784450374892938663230184845572282610507960486447237787127956585215284903049828128236486689032 (-7098387947959725088920489/1709500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span10p0Region2Part0_7 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3199810848050594182115628796281080928215543825632750340409061071364639340724168191167846734205754532973298492844032947870709346469394838598460113671209399321961794479951850263342061602610191320153433409555873193962625998148907057028844075565236486 (-538162611785837654882091/131500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span10p0Region2Part0_8 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 2017541544425939904668647946951241478177520730076415265793195122530914246336387494420882380514555517873068224824836565764950472256549236006350178762645652277270780123892750266515532389251455490857626293859540632305142115400548782065404546828546310 (-6986340828191121816035901/1709500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span10p0Region2Part0_9 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3551547827977064687238988408556456447283929713591905176374222407770930737371346199028441594423089305611407439566877340609506201819063159030866663709777096957607587428262369855862802112580370983029286705476138817873621033390507363447164198950662406 (-3496402929701822655841083/854750000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span10p0Region2Part0_10 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 1933473302210700626581755687473990764345013869457620008469748768611213357070156630226797191245232397091127830439293760889954950533978881447055961006097136836990983489410126774823518980830223911956399470556416120692890496442315083701825322040910086 (-7118680371572307131105013/1709500000000000000000000:ℚ) true)
private def leaf_Hlawka320_advB1Span10p0Region2Part0_11 : ReplayLeaf 82 9 := (decodeReplayLeaf 16 3304725986216946973344889730519068130436680762596178839724328080310532843902047258909432321469351870547705842888540270136946105807117184227955804374894323143115872185365833176857539367792947687196116262838194852859057165888918039599838343566610694 (-7066023968122906310114559/1709500000000000000000000:ℚ) true)

private def tree_Hlawka320_advB1Span10p0Region2Part0 : ChartTree 82 9 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.leaf leaf_Hlawka320_advB1Span10p0Region2Part0_0)
          (.leaf leaf_Hlawka320_advB1Span10p0Region2Part0_1))
        (.leaf leaf_Hlawka320_advB1Span10p0Region2Part0_2))
      (.leaf leaf_Hlawka320_advB1Span10p0Region2Part0_3))
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.leaf leaf_Hlawka320_advB1Span10p0Region2Part0_4)
          (.split 0 false
            (.leaf leaf_Hlawka320_advB1Span10p0Region2Part0_5)
            (.leaf leaf_Hlawka320_advB1Span10p0Region2Part0_6)))
        (.split 2 false
          (.leaf leaf_Hlawka320_advB1Span10p0Region2Part0_7)
          (.leaf leaf_Hlawka320_advB1Span10p0Region2Part0_8)))
      (.split 1 true
        (.split 2 false
          (.leaf leaf_Hlawka320_advB1Span10p0Region2Part0_9)
          (.leaf leaf_Hlawka320_advB1Span10p0Region2Part0_10))
        (.leaf leaf_Hlawka320_advB1Span10p0Region2Part0_11)))

private def supportIndex_Hlawka320_advB1Span10p0Region2Part0 {n : ℕ} (start : ℕ) (h : start+n≤82)
    (j : Fin n) : Fin 82 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka320_advB1Span10p0Region2Part0_through48 : ∀ j : Fin 48, ((model_Hlawka320_advB1Span10p0Region2Part0.support (supportIndex_Hlawka320_advB1Span10p0Region2Part0 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span10N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_Hlawka320_advB1Span10p0Region2Part0_through82 : ∀ j : Fin 34, ((model_Hlawka320_advB1Span10p0Region2Part0.support (supportIndex_Hlawka320_advB1Span10p0Region2Part0 48 (by decide) j)).witness).Valid supportGridAdverse375BLower320B1Span10N128 (33/23:ℚ) := by
  decide +kernel

private theorem support_Hlawka320_advB1Span10p0Region2Part0 : ∀ j, ((model_Hlawka320_advB1Span10p0Region2Part0.support j).witness).Valid supportGridAdverse375BLower320B1Span10N128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht48 : j.val<48
  · let a : Fin 48 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka320_advB1Span10p0Region2Part0 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka320_advB1Span10p0Region2Part0_through48 a
    rwa [hEq] at hValid
  by_cases ht82 : j.val<82
  · let a : Fin 34 := ⟨j.val-48,by omega⟩
    have hEq : supportIndex_Hlawka320_advB1Span10p0Region2Part0 48 (by decide) a=j := by
      apply Fin.ext
      change 48+(j.val-48)=j.val
      omega
    have hValid := support_Hlawka320_advB1Span10p0Region2Part0_through82 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka320_advB1Span10p0Region2Part0_0_valid : leaf_Hlawka320_advB1Span10p0Region2Part0_0.Valid model_Hlawka320_advB1Span10p0Region2Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span10p0Region2Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_Hlawka320_advB1Span10p0Region2Part0_0 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span10p0Region2Part0_1_valid : leaf_Hlawka320_advB1Span10p0Region2Part0_1.Valid model_Hlawka320_advB1Span10p0Region2Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span10p0Region2Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka320_advB1Span10p0Region2Part0_1 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span10p0Region2Part0_2_valid : leaf_Hlawka320_advB1Span10p0Region2Part0_2.Valid model_Hlawka320_advB1Span10p0Region2Part0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span10p0Region2Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_Hlawka320_advB1Span10p0Region2Part0_2 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span10p0Region2Part0_3_valid : leaf_Hlawka320_advB1Span10p0Region2Part0_3.Valid model_Hlawka320_advB1Span10p0Region2Part0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span10p0Region2Part0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka320_advB1Span10p0Region2Part0_3 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span10p0Region2Part0_4_valid : leaf_Hlawka320_advB1Span10p0Region2Part0_4.Valid model_Hlawka320_advB1Span10p0Region2Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span10p0Region2Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_Hlawka320_advB1Span10p0Region2Part0_4 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span10p0Region2Part0_5_valid : leaf_Hlawka320_advB1Span10p0Region2Part0_5.Valid model_Hlawka320_advB1Span10p0Region2Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span10p0Region2Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 false false) leaf_Hlawka320_advB1Span10p0Region2Part0_5 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span10p0Region2Part0_6_valid : leaf_Hlawka320_advB1Span10p0Region2Part0_6.Valid model_Hlawka320_advB1Span10p0Region2Part0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span10p0Region2Part0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_Hlawka320_advB1Span10p0Region2Part0_6 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span10p0Region2Part0_7_valid : leaf_Hlawka320_advB1Span10p0Region2Part0_7.Valid model_Hlawka320_advB1Span10p0Region2Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span10p0Region2Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 2 false false) leaf_Hlawka320_advB1Span10p0Region2Part0_7 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span10p0Region2Part0_8_valid : leaf_Hlawka320_advB1Span10p0Region2Part0_8.Valid model_Hlawka320_advB1Span10p0Region2Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span10p0Region2Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 2 false true) leaf_Hlawka320_advB1Span10p0Region2Part0_8 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span10p0Region2Part0_9_valid : leaf_Hlawka320_advB1Span10p0Region2Part0_9.Valid model_Hlawka320_advB1Span10p0Region2Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span10p0Region2Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 2 false false) leaf_Hlawka320_advB1Span10p0Region2Part0_9 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span10p0Region2Part0_10_valid : leaf_Hlawka320_advB1Span10p0Region2Part0_10.Valid model_Hlawka320_advB1Span10p0Region2Part0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span10p0Region2Part0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 2 false true) leaf_Hlawka320_advB1Span10p0Region2Part0_10 (by decide +kernel)
private theorem leaf_Hlawka320_advB1Span10p0Region2Part0_11_valid : leaf_Hlawka320_advB1Span10p0Region2Part0_11.Valid model_Hlawka320_advB1Span10p0Region2Part0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka320_advB1Span10p0Region2Part0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true).bisect 1 true true) leaf_Hlawka320_advB1Span10p0Region2Part0_11 (by decide +kernel)

private theorem valid_Hlawka320_advB1Span10p0Region2Part0 : tree_Hlawka320_advB1Span10p0Region2Part0.Valid model_Hlawka320_advB1Span10p0Region2Part0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) := by
  exact ⟨⟨⟨⟨leaf_Hlawka320_advB1Span10p0Region2Part0_0_valid,leaf_Hlawka320_advB1Span10p0Region2Part0_1_valid⟩,leaf_Hlawka320_advB1Span10p0Region2Part0_2_valid⟩,leaf_Hlawka320_advB1Span10p0Region2Part0_3_valid⟩,⟨⟨⟨leaf_Hlawka320_advB1Span10p0Region2Part0_4_valid,⟨leaf_Hlawka320_advB1Span10p0Region2Part0_5_valid,leaf_Hlawka320_advB1Span10p0Region2Part0_6_valid⟩⟩,⟨leaf_Hlawka320_advB1Span10p0Region2Part0_7_valid,leaf_Hlawka320_advB1Span10p0Region2Part0_8_valid⟩⟩,⟨⟨leaf_Hlawka320_advB1Span10p0Region2Part0_9_valid,leaf_Hlawka320_advB1Span10p0Region2Part0_10_valid⟩,leaf_Hlawka320_advB1Span10p0Region2Part0_11_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka320_advB1Span10p0Region2Part0 (p : ℝ) (hpa : (263/80 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])  (hRegion : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).Contains X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]]) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka320_advB1Span10p0Region2Part0.orders model_Hlawka320_advB1Span10p0Region2Part0.signs := by
    simpa only [model_Hlawka320_advB1Span10p0Region2Part0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka320_advB1Span10p0Region2Part0.orders model_Hlawka320_advB1Span10p0Region2Part0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka320_advB1Span10p0Region2Part0.orders model_Hlawka320_advB1Span10p0Region2Part0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka320_advB1Span10p0Region2Part0.caps j).Valid (263/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka320_advB1Span10p0Region2Part0_0_valid
    · exact cap_Hlawka320_advB1Span10p0Region2Part0_1_valid
    · exact cap_Hlawka320_advB1Span10p0Region2Part0_2_valid
    · exact cap_Hlawka320_advB1Span10p0Region2Part0_3_valid
    · exact cap_Hlawka320_advB1Span10p0Region2Part0_4_valid
    · exact cap_Hlawka320_advB1Span10p0Region2Part0_5_valid
    · exact cap_Hlawka320_advB1Span10p0Region2Part0_6_valid
    · exact cap_Hlawka320_advB1Span10p0Region2Part0_7_valid
    · exact cap_Hlawka320_advB1Span10p0Region2Part0_8_valid
  have hExtra : model_Hlawka320_advB1Span10p0Region2Part0.extra.eval (chartPoint p X)≤model_Hlawka320_advB1Span10p0Region2Part0.extra.bound := by
    simp only [model_Hlawka320_advB1Span10p0Region2Part0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka320_advB1Span10p0Region2Part0.signs i (model_Hlawka320_advB1Span10p0Region2Part0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka320_advB1Span10p0Region2Part0 p (263/80 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span10N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span10N128,support_Hlawka320_advB1Span10p0Region2Part0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_Hlawka320_advB1Span10p0Region2Part0] using hRegion) tree_Hlawka320_advB1Span10p0Region2Part0 valid_Hlawka320_advB1Span10p0Region2Part0

end HlawkaSchatten.DiagonalCutoff4
end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (263/80 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (408340481/341900000 : ℝ) (382364577/170950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]]) (hRegion : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).Contains X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]]) : False := by
  exact middlePrimal_replay_Hlawka320_advB1Span10p0Region2Part0 p ha hb X hFrame hRegion
#print axioms solution
