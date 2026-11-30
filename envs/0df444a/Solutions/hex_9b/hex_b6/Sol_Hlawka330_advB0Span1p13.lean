-- Prove2me | solution 1 for Hlawka330.advB0Span1p13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:29:45.29684+00:00
-- url     : https://prove2.me/submissions/512c8401-a749-46c9-be03-763d49c18d8e

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span1N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224202940460, 10224202940463), (10449894405970, 10449894405973), (10677061500541, 10677061500544),
  (10905691631365, 10905691631368), (11135772497313, 11135772497316), (11367292078040, 11367292078043), (11600238623640, 11600238623643),
  (11834600644831, 11834600644834), (12070366903616, 12070366903619), (12307526404417, 12307526404420), (12546068385626, 12546068385629),
  (12785982311563, 12785982311566), (13027257864818, 13027257864821), (13269884938942, 13269884938945), (13513853631476, 13513853631479),
  (13759154237298, 13759154237301), (14005777242265, 14005777242268), (14253713317137, 14253713317140), (14502953311765, 14502953311768),
  (14753488249535, 14753488249538), (15005309322039, 15005309322042), (15258407883980, 15258407883983), (15512775448284, 15512775448287),
  (15768403681415, 15768403681418), (16025284398879, 16025284398882), (16283409560908, 16283409560911), (16542771268320, 16542771268323),
  (16803361758538, 16803361758541), (17065173401764, 17065173401767), (17328198697302, 17328198697305), (17592430270018, 17592430270021),
  (17857860866941, 17857860866944), (18124483353978, 18124483353981), (18392290712761, 18392290712764), (18661276037606, 18661276037609),
  (18931432532579, 18931432532582), (19202753508671, 19202753508674), (19475232381071, 19475232381074), (19748862666534, 19748862666537),
  (20023637980843, 20023637980846), (20299552036355, 20299552036358), (20576598639634, 20576598639637), (20854771689161, 20854771689164),
  (21134065173123, 21134065173126), (21414473167273, 21414473167276), (21695989832861, 21695989832864), (21978609414632, 21978609414635),
  (22262326238893, 22262326238896), (22547134711633, 22547134711636), (22833029316709, 22833029316712), (23120004614088, 23120004614091),
  (23408055238142, 23408055238145), (23697175895997, 23697175896000), (23987361365932, 23987361365935), (24278606495825, 24278606495828),
  (24570906201649, 24570906201652), (24864255466011, 24864255466014), (25158649336732, 25158649336735), (25454082925473, 25454082925476),
  (25750551406400, 25750551406403), (26048050014880, 26048050014883), (26346574046228, 26346574046231), (26646118854479, 26646118854482),
  (26946679851197, 26946679851200)
]

def supportGridAdverse375BLower330B0Span1N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span1N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span1N64 : supportGridAdverse375BLower330B0Span1N64.Valid (133/93:ℚ) (133/93:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span1p13_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p13_0_0_valid : cap_adv330B0Span1p13_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p13_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p13_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p13_0_1_valid : cap_adv330B0Span1p13_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p13_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p13_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p13_0_2_valid : cap_adv330B0Span1p13_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p13_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p13_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p13_0_3_valid : cap_adv330B0Span1p13_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p13_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p13_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p13_0_4_valid : cap_adv330B0Span1p13_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p13_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p13_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p13_0_5_valid : cap_adv330B0Span1p13_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p13_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p13_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p13_0_6_valid : cap_adv330B0Span1p13_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p13_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p13_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p13_0_7_valid : cap_adv330B0Span1p13_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p13_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p13_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p13_0_8_valid : cap_adv330B0Span1p13_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p13_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p13_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p13_0_9_valid : cap_adv330B0Span1p13_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p13_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span1p13_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span1p13_0_10_valid : cap_adv330B0Span1p13_0_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span1p13_0_10) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span1p13_0 : ChartReplay 64 89 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span1N64 (by decide) (133/93:ℚ) 503337794194509487701498884751847344374356038385016840368804457401266833277988690366823657779185293535929516927169187239706007838304252482214457039657439034030108788673045152982458310775673909287094547539381887446288137538128458698593136876051971042289733716106717357990092662249614118296514446597440316064608664605073318073648613625282012562294620970866226456607709511776693927357345765021569195418852182228180932076607628768729882293075107368036451072405365525011578174499489365744712038397214272152024049600286654444585619051671510187581603218117107883716466590066744188526959736262207535111700697648641681552610743631451801591332588202419452074406983256594422454265533263733604636326329120829588578041495404698901129005062395352453011511392652169243755313457150518973612222398520109560158844356806158997087567113024893950382096064230415760917274127265083165021610589286904716673602663354432395921155676664017413890819928115376821266273026653386368087670350770061283749068590027026920542789024281534778775292923833931967967844694165527364671692398946901256144043512813991683280292703358237764370125252420604733813521223719771823717595080503027445597581642983640885608791514739460325038437504380562647975124018572425487605403790147992737694247770029851061981965405785978880118008849682663932012477462761728698465466508116840850554569246744520117470074400508040858116901004244004849578106732123790160768479180073835972835349458337988041289090010274498810699676515223745647594468791835787810308210824889550446857661367721563857134247961082851213313110037546937163950187975885386626975452968177113013416805805330922863005467359938487111737806028476509830942042217154275838514972264022562980035991498569708646579333923606580504891505048123848901785498174092726237465418183638526203089472609766910152068300838538735611706619253589747373296360469737448224669919423942058929780283140910314489387077398054305128804494609286801672535324712096580216945309014567548975009113385314725390249575787418627196406539218510325079977317725259932738598204391823738593562349495649064708856116167760500442327628476660297616583253147815374715967052040959088029502626297409004099137475829575686326521758844140761850110465930397709450879007647099939881696978549070627341410366954111335220506114058824609990222696617819481070963 j.val
  caps := ![cap_adv330B0Span1p13_0_0,cap_adv330B0Span1p13_0_1,cap_adv330B0Span1p13_0_2,cap_adv330B0Span1p13_0_3,cap_adv330B0Span1p13_0_4,cap_adv330B0Span1p13_0_5,cap_adv330B0Span1p13_0_6,cap_adv330B0Span1p13_0_7,cap_adv330B0Span1p13_0_8,cap_adv330B0Span1p13_0_9,cap_adv330B0Span1p13_0_10]
  extra := asRow 0 0

private def leaf_adv330B0Span1p13_0_0 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3640870882316315043175573363957539358418985213910275723451315665631308635686542971236254072764302622394999892129419522530842897776914702011532995184591463002563316681709615825170860912942301860144431578828188461776011064484424011045036981377015938 (-131044861903416801/31250000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_1 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3625384236467432460631862999946754382603815458014762843773598551660290221848885377954579694201707033368122528091050212004236770461198887202118051619174296123133807992813133658839588574352577140591229449734136545941481740755952519324464937134796928 (-2087799318000664149093/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_2 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3639387275151930636437293858988764024941966748501176812542687010625376368216131352868154825705687469502665450703955937294828179648834662518119180760254050661649233335502942343968116212709667439957991237235996168242970865888938866271119391798644866 (-523965845217335253/125000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_3 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3538911549922787735907535655443520249240970696280530861532322489189834073727454980615117658378031645604214844003044105862927925950914720019078598965976826859114161019617329324220734887836111926147050342902423990190964925611798805426076535754711170 (-1019000551942641681/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_4 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3614872788934213043376350589620461854985235680744765168183868959276395951342788379423028125440736972485175960497654599730571301051039272968291979961051454181235434864870390093243758200252282384473948166628390942029238515867106914566072102198681730 (-41634917924906871/10000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_5 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3312879300864750893999400724843756766406970847225656877641060492619466533231474668591472917986653279980200272905230983925205677568907736065170742315742658387498512025476747891119666905793407955031480540330966344115923355306878001078046295427702914 (-1907832834703654017/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_6 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 2995619784455181428122365519875005640526018655703301411242863270532888848589235920484248063278885093135314741832726074884188396070043874078119527272999941201949013329409454032297104942473483114015905733522586457167529709606581960335016701032390786 (-69005132380099659/20000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_7 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3620539715606493874799986815627893569214304138970515165152459631311472969591541409938512002878388771961197648608414315499994569161827353929219195962997042862021637324400166676252800966088357374366887279020688964441193823417826692665843815857422597 (-1042504716714891783/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_8 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3602074941764594148036089982095568862344895625281921695494846824395383747222463068327352056116702202178351895059919945580496259938338496071571944601739088780971821560352469648317554569810779190564030371449993373932214738943565956823109237571616898 (-518593963732943871/125000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_9 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3596745062384350506585435783609700408657546264037214889646176760394618384601102020040257651788999492094503653707252799671412838964005094322976100502977551344936939347086216474615139075663510451720425916049942917675324043666861272928417766521352322 (-2095249610502488733/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_10 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3615963113481713798081067853547402585933749614950781127127279430056309625455497797318130004417322228053701031535237638865787059784933842202850976070086182639104362214720946013389015675489114263265617880223885853432302818222999823609143352814715010 (-104118691477246763841/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_11 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3627600283342177796689131985385548275316361938737108937512717788986735117153235653083221929962728439864315079668697944056620300616573103511674459901339645706927680380367281645427862710710288471229983567210417466209932956803872519717947894113927425 (-2089075466062315233/500000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_12 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3502562718574070150498163401715938116985420176503448907723309003434045464314983969863281747374544847520508259685151637102574859915916710356208474330389715034523993001297105596780508251295429475989834985244169136245645129930219016291815030624780549 (-1008534183410721489/250000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_13 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 2192473048126698811850145418133524133219014299468222032999549497701684971288620281407510583572921261919287648701548202482471955912089667387226097058212186764194119340778602863990823198280870528085690410535556378742201362065317286227769690642620546 (-20680337966689881567/5000000000000000000:ℚ) true)
private def leaf_adv330B0Span1p13_0_14 : ReplayLeaf 89 11 := (decodeReplayLeaf 16 3485341164766863500752692625518371169604972096414012327893071811620586307887859897820346092391552456249065890073026517835000364129485995011903388721503632852943143511531885599946311633337024791916923745386931505958974762525726676693593025387176066 (-16206519695013551391/4000000000000000000:ℚ) true)

private def tree_adv330B0Span1p13_0 : ChartTree 89 11 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.leaf leaf_adv330B0Span1p13_0_0)
                      (.leaf leaf_adv330B0Span1p13_0_1))
                    (.leaf leaf_adv330B0Span1p13_0_2))
                  (.leaf leaf_adv330B0Span1p13_0_3))
                (.leaf leaf_adv330B0Span1p13_0_4))
              (.leaf leaf_adv330B0Span1p13_0_5))
            (.leaf leaf_adv330B0Span1p13_0_6))
          (.leaf leaf_adv330B0Span1p13_0_7))
        (.split 0 false
          (.leaf leaf_adv330B0Span1p13_0_8)
          (.leaf leaf_adv330B0Span1p13_0_9)))
      (.leaf leaf_adv330B0Span1p13_0_10))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv330B0Span1p13_0_11)
        (.split 1 false
          (.leaf leaf_adv330B0Span1p13_0_12)
          (.leaf leaf_adv330B0Span1p13_0_13)))
      (.leaf leaf_adv330B0Span1p13_0_14))

private theorem support_adv330B0Span1p13_0 : ∀ j, ((model_adv330B0Span1p13_0.support j).witness).Valid supportGridAdverse375BLower330B0Span1N64 (133/93:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span1p13_0_0_valid : leaf_adv330B0Span1p13_0_0.Valid model_adv330B0Span1p13_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span1p13_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_1_valid : leaf_adv330B0Span1p13_0_1.Valid model_adv330B0Span1p13_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span1p13_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_2_valid : leaf_adv330B0Span1p13_0_2.Valid model_adv330B0Span1p13_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span1p13_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_3_valid : leaf_adv330B0Span1p13_0_3.Valid model_adv330B0Span1p13_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span1p13_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_4_valid : leaf_adv330B0Span1p13_0_4.Valid model_adv330B0Span1p13_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span1p13_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_5_valid : leaf_adv330B0Span1p13_0_5.Valid model_adv330B0Span1p13_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span1p13_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_6_valid : leaf_adv330B0Span1p13_0_6.Valid model_adv330B0Span1p13_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv330B0Span1p13_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_7_valid : leaf_adv330B0Span1p13_0_7.Valid model_adv330B0Span1p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span1p13_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_8_valid : leaf_adv330B0Span1p13_0_8.Valid model_adv330B0Span1p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span1p13_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_9_valid : leaf_adv330B0Span1p13_0_9.Valid model_adv330B0Span1p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span1p13_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_10_valid : leaf_adv330B0Span1p13_0_10.Valid model_adv330B0Span1p13_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span1p13_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_11_valid : leaf_adv330B0Span1p13_0_11.Valid model_adv330B0Span1p13_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span1p13_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_12_valid : leaf_adv330B0Span1p13_0_12.Valid model_adv330B0Span1p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B0Span1p13_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_13_valid : leaf_adv330B0Span1p13_0_13.Valid model_adv330B0Span1p13_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv330B0Span1p13_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span1p13_0_14_valid : leaf_adv330B0Span1p13_0_14.Valid model_adv330B0Span1p13_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span1p13_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span1p13_0_14 (by decide +kernel)

private theorem valid_adv330B0Span1p13_0 : tree_adv330B0Span1p13_0.Valid model_adv330B0Span1p13_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span1p13_0_0_valid,leaf_adv330B0Span1p13_0_1_valid⟩,leaf_adv330B0Span1p13_0_2_valid⟩,leaf_adv330B0Span1p13_0_3_valid⟩,leaf_adv330B0Span1p13_0_4_valid⟩,leaf_adv330B0Span1p13_0_5_valid⟩,leaf_adv330B0Span1p13_0_6_valid⟩,leaf_adv330B0Span1p13_0_7_valid⟩,⟨leaf_adv330B0Span1p13_0_8_valid,leaf_adv330B0Span1p13_0_9_valid⟩⟩,leaf_adv330B0Span1p13_0_10_valid⟩,⟨⟨leaf_adv330B0Span1p13_0_11_valid,⟨leaf_adv330B0Span1p13_0_12_valid,leaf_adv330B0Span1p13_0_13_valid⟩⟩,leaf_adv330B0Span1p13_0_14_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span1p13_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span1p13_0.orders model_adv330B0Span1p13_0.signs := by
    simpa only [model_adv330B0Span1p13_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span1p13_0.orders model_adv330B0Span1p13_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span1p13_0.orders model_adv330B0Span1p13_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span1p13_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span1p13_0_0_valid
    · exact cap_adv330B0Span1p13_0_1_valid
    · exact cap_adv330B0Span1p13_0_2_valid
    · exact cap_adv330B0Span1p13_0_3_valid
    · exact cap_adv330B0Span1p13_0_4_valid
    · exact cap_adv330B0Span1p13_0_5_valid
    · exact cap_adv330B0Span1p13_0_6_valid
    · exact cap_adv330B0Span1p13_0_7_valid
    · exact cap_adv330B0Span1p13_0_8_valid
    · exact cap_adv330B0Span1p13_0_9_valid
    · exact cap_adv330B0Span1p13_0_10_valid
  have hExtra : model_adv330B0Span1p13_0.extra.eval (chartPoint p X)≤model_adv330B0Span1p13_0.extra.bound := by
    simp only [model_adv330B0Span1p13_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span1p13_0.signs i (model_adv330B0Span1p13_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span1p13_0 p (33/10 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridAdverse375BLower330B0Span1N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span1N64,support_adv330B0Span1p13_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span1p13_0 valid_adv330B0Span1p13_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(133/40 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span1p13_0 p ha hb X h

#print axioms solution
