-- Prove2me | solution 1 for Hlawka330.advB0Span2p50
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:11:35.948251+00:00
-- url     : https://prove2.me/submissions/147f1258-c49c-46a1-9868-48e5ef603c3a

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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
private def cap_adv330B0Span2p50_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p50_0_0_valid : cap_adv330B0Span2p50_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p50_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p50_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p50_0_1_valid : cap_adv330B0Span2p50_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p50_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p50_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p50_0_2_valid : cap_adv330B0Span2p50_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p50_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p50_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p50_0_3_valid : cap_adv330B0Span2p50_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p50_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p50_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p50_0_4_valid : cap_adv330B0Span2p50_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p50_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p50_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p50_0_5_valid : cap_adv330B0Span2p50_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p50_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p50_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p50_0_6_valid : cap_adv330B0Span2p50_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p50_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p50_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p50_0_7_valid : cap_adv330B0Span2p50_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p50_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p50_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p50_0_8_valid : cap_adv330B0Span2p50_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p50_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p50_0 : ChartReplay 64 27 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 121390113998109123888120061624814143817192635639372756681876371654046238300273301053230790044537095606068814122286194991700753049553382411624177330628513571163282553085517233441039548853826456784252419549157195810331885975960127376922315121493834080217283950172804900213514502476117474024927436628922145997837794915479304357760875569580492084082610662516000675426657515615712116167325118503664999639315673169903954420386167919212360902386770291901846950703448588966922668257862623781644045340810407954211364117866328437320578514782681667694386381394048774811430635133730198051790994432828709201892870420027573963742611453789322880737882878510794358874788746697758586560810307927335923463477497644159 j.val
  caps := ![cap_adv330B0Span2p50_0_0,cap_adv330B0Span2p50_0_1,cap_adv330B0Span2p50_0_2,cap_adv330B0Span2p50_0_3,cap_adv330B0Span2p50_0_4,cap_adv330B0Span2p50_0_5,cap_adv330B0Span2p50_0_6,cap_adv330B0Span2p50_0_7,cap_adv330B0Span2p50_0_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p50_0_0 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 360011439570695918112990710091091140849942613904257442875260262756119601649788363190489924476546449258832081671898846430153779377362720428170506609229959112623062327594322799337396307849560973670486639566663916793301774544731013388421208613638400 (-2063366857489384490943/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_0_1 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 1108540860383430405674046335451016157448361922544143657588941633969482889398759088266495122383218473712759794248928389671037894916935040535085811074865703096082082210569781867167327074392650683839849844885795445810138980228923914092778050851283073 (-1963657044205861139151/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_0_2 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 2579345437056690195015631645422366401850518978875420331228288128146318572877822978252824986277535992973581243374813121687006442624804364159151987019157709794905284656766483019371024583915515605946931306485290489264951536460411788177661407999009027 (-31780429030195783269/7812500000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_0_3 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 2174750794157604419347246463669589979590167264019267253528501483291933925742581788814874444453157164762103300645857844115001975021699900691540023914229115435205212241217537897517527575573316246459643664154992480460168590462261575146306810471567621 (-1044045359791633937601/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_0_4 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 890065503338495142147150966539060118894141519800043753701655675155664981673834862151007603129689103025443529219415035342621403314528027381654337025214788439851817225482559972102215647237698701202736298497727356754900088948107678463658776065466627 (-1012529877645251570703/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_0_5 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 1108504577008020790121672751592290872452019156931918845113443824859362118889462023408147881461314706264022994717901103398971709699363164864883026262977547692528639313040933842468011102445252149256684522052915439581323146299203258977926404414558467 (-258820088087313072807/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_0_6 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 3517385766752224667715191410713806169222777037213008811457809103209422180606251627191233697294134589979426432927264519249919847977760001540052960330855451161821143655407169713761857883611083368146788868850866375484326728205397122406008459943116928 (-2025604756946450871/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_0_7 : ReplayLeaf 27 9 := (decodeReplayLeaf 16 3306923539770414909396566603022234116119587391321732002416771496447730977884543382147618098722786126227483567401334129732478427999077551062684298186865060782420386645376453177107253434370342349850777282694664165559089811136815803405279768614142082 (-238050376938199742793/62500000000000000000:ℚ) true)

private def tree_adv330B0Span2p50_0 : ChartTree 27 9 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv330B0Span2p50_0_0)
          (.leaf leaf_adv330B0Span2p50_0_1))
        (.leaf leaf_adv330B0Span2p50_0_2))
      (.leaf leaf_adv330B0Span2p50_0_3))
    (.split 2 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv330B0Span2p50_0_4)
          (.leaf leaf_adv330B0Span2p50_0_5))
        (.leaf leaf_adv330B0Span2p50_0_6))
      (.leaf leaf_adv330B0Span2p50_0_7))

private theorem support_adv330B0Span2p50_0 : ∀ j, ((model_adv330B0Span2p50_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p50_0_0_valid : leaf_adv330B0Span2p50_0_0.Valid model_adv330B0Span2p50_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv330B0Span2p50_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_0_1_valid : leaf_adv330B0Span2p50_0_1.Valid model_adv330B0Span2p50_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p50_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_0_2_valid : leaf_adv330B0Span2p50_0_2.Valid model_adv330B0Span2p50_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p50_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_0_3_valid : leaf_adv330B0Span2p50_0_3.Valid model_adv330B0Span2p50_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p50_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_0_4_valid : leaf_adv330B0Span2p50_0_4.Valid model_adv330B0Span2p50_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p50_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_0_5_valid : leaf_adv330B0Span2p50_0_5.Valid model_adv330B0Span2p50_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p50_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_0_6_valid : leaf_adv330B0Span2p50_0_6.Valid model_adv330B0Span2p50_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_adv330B0Span2p50_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_0_7_valid : leaf_adv330B0Span2p50_0_7.Valid model_adv330B0Span2p50_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p50_0_7 (by decide +kernel)

private theorem valid_adv330B0Span2p50_0 : tree_adv330B0Span2p50_0.Valid model_adv330B0Span2p50_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p50_0_0_valid,leaf_adv330B0Span2p50_0_1_valid⟩,leaf_adv330B0Span2p50_0_2_valid⟩,leaf_adv330B0Span2p50_0_3_valid⟩,⟨⟨⟨leaf_adv330B0Span2p50_0_4_valid,leaf_adv330B0Span2p50_0_5_valid⟩,leaf_adv330B0Span2p50_0_6_valid⟩,leaf_adv330B0Span2p50_0_7_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p50_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p50_0.orders model_adv330B0Span2p50_0.signs := by
    simpa only [model_adv330B0Span2p50_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p50_0.orders model_adv330B0Span2p50_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p50_0.orders model_adv330B0Span2p50_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p50_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p50_0_0_valid
    · exact cap_adv330B0Span2p50_0_1_valid
    · exact cap_adv330B0Span2p50_0_2_valid
    · exact cap_adv330B0Span2p50_0_3_valid
    · exact cap_adv330B0Span2p50_0_4_valid
    · exact cap_adv330B0Span2p50_0_5_valid
    · exact cap_adv330B0Span2p50_0_6_valid
    · exact cap_adv330B0Span2p50_0_7_valid
    · exact cap_adv330B0Span2p50_0_8_valid
  have hExtra : model_adv330B0Span2p50_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p50_0.extra.bound := by
    simp only [model_adv330B0Span2p50_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p50_0.signs i (model_adv330B0Span2p50_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p50_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p50_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p50_0 valid_adv330B0Span2p50_0
private def model_adv330B0Span2p50_1 : ChartReplay 64 35 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 584200191502274408902468461009395834526793318849721978330896963848692688169756677606234716805619225994938318930374867100080022154638725128899746803874447752127564972829945051172450602143681558399167973377208111598578500849243891145964899644484661411593630962354742991843853037908897967525403867222124965155027023682253307399596371346832440451687967225487272501486804660894375305332674621523247100222703518681629431909246784090236564844432355438669271962992210840087935680076364659677679967783698479094853367275343305087403020565477678911922477809821933367414407675820160275385268902391957809117229318999949613975449481875891822630530660415584101673236542874678465441452541085572054034181754969571250081242650357839084711172595875050575389368270026798475333430394641474042382182240929460263999509590728332908062383039823316221820272605333569255801955153729316277394981711171355079562724264040291742034719120 j.val
  caps := ![cap_adv330B0Span2p50_0_3,cap_adv330B0Span2p50_0_4,cap_adv330B0Span2p50_0_0,cap_adv330B0Span2p50_0_7,cap_adv330B0Span2p50_0_2,cap_adv330B0Span2p50_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p50_1_0 : ReplayLeaf 35 6 := (decodeReplayLeaf 13 75214480723805860581188221370372936312537180993768226684488212800908162356517656164919521790925836369947131903909802770569800576327795153638929708513724228097302062093637718029220209505555734488100993 (-399316006385927748807/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_1_1 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 1809155830907481113848179302440110500425385852323889358959924355561407151474296542051870466023301954999365615875129976528776396188398943544378744515273988583643578330488521633847255712031976026428673861696910040983277434819946444296851060770431105 (-99080589244974090561/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_1_2 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 1610677328208124636400265731489541971381369383744815705446843101223430695630062150710577819492550916451396865085706542255625637152149989328640975391892992694541945967760685616369687606596744238431511317971173336273037430532930432817832116854800513 (-25243531447523930793/6250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_1_3 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 687320044434585976110729477383593669692369156886116395224329314252240621015596981667984294479930001759805592775136860305380659768173962803863643950477479606181872275646719159413968557655274066865440583243446101542849557158877998909142583289860225 (-20055133881610173/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_1_4 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 1918806275151502740580834843434634341930328315123902964836540649618212176478966870264838896105346619646165636202954795615129989552026823203540261727065452428448110579932282874144544485815360624539600236995132990621958156789456346226652856070672513 (-1985314373202036921/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_1_5 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 1600264572497898394917743721500469619579886516155426419554850239936016765083668292975529773203164415921275542668670850538824439550941520620898290855577933428817942263588716356007870598011485516153798397158486209023875060596211872043349296833216641 (-25243427917914444321/6250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_1_6 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 621808964526845775846538884964141391829626944007376263791617482433515550738995942815745253629276894510869263402888678150154645736635998097610310288710229079764159901380726385957320309266118725636228227044495754016020481138899333421537901436383361 (-2005511573406710667/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_1_7 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 1504862164374920821837624047908114606678806115260015882240465012076642735891513173504143659533406378239861545413104176846080815667606732871875904213584832229033858956838743539356625251455890282292924901827282713426796185996458037698480256485630081 (-2091533749291365722403/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_1_8 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 1385667968192251461921159105098933455313822375342126588262656036122372538343453012350974817725093909117832186735309276161806430087860895764385109122775189105301438340918608623118337295731576937889826601007629890897970782621128697830348840943260163 (-82392571813235587281/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_1_9 : ReplayLeaf 35 6 := (decodeReplayLeaf 12 7926663038342193604615358772058972666007159511791377476225654687779575038174799373681214397925985066851941212775201195039386976312206864286022216760276758936358693279839324443339031043 (-2091749600624562440193/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p50_1 : ChartTree 35 6 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_adv330B0Span2p50_1_0)
      (.split 2 true
        (.leaf leaf_adv330B0Span2p50_1_1)
        (.split 1 true
          (.leaf leaf_adv330B0Span2p50_1_2)
          (.leaf leaf_adv330B0Span2p50_1_3))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv330B0Span2p50_1_4)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p50_1_5)
          (.leaf leaf_adv330B0Span2p50_1_6)))
      (.split 1 true
        (.leaf leaf_adv330B0Span2p50_1_7)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p50_1_8)
          (.leaf leaf_adv330B0Span2p50_1_9))))

private theorem support_adv330B0Span2p50_1 : ∀ j, ((model_adv330B0Span2p50_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p50_1_0_valid : leaf_adv330B0Span2p50_1_0.Valid model_adv330B0Span2p50_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false) leaf_adv330B0Span2p50_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_1_1_valid : leaf_adv330B0Span2p50_1_1.Valid model_adv330B0Span2p50_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p50_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_1_2_valid : leaf_adv330B0Span2p50_1_2.Valid model_adv330B0Span2p50_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B0Span2p50_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_1_3_valid : leaf_adv330B0Span2p50_1_3.Valid model_adv330B0Span2p50_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv330B0Span2p50_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_1_4_valid : leaf_adv330B0Span2p50_1_4.Valid model_adv330B0Span2p50_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv330B0Span2p50_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_1_5_valid : leaf_adv330B0Span2p50_1_5.Valid model_adv330B0Span2p50_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv330B0Span2p50_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_1_6_valid : leaf_adv330B0Span2p50_1_6.Valid model_adv330B0Span2p50_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p50_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_1_7_valid : leaf_adv330B0Span2p50_1_7.Valid model_adv330B0Span2p50_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv330B0Span2p50_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_1_8_valid : leaf_adv330B0Span2p50_1_8.Valid model_adv330B0Span2p50_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv330B0Span2p50_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_1_9_valid : leaf_adv330B0Span2p50_1_9.Valid model_adv330B0Span2p50_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p50_1_9 (by decide +kernel)

private theorem valid_adv330B0Span2p50_1 : tree_adv330B0Span2p50_1.Valid model_adv330B0Span2p50_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p50_1_0_valid,⟨leaf_adv330B0Span2p50_1_1_valid,⟨leaf_adv330B0Span2p50_1_2_valid,leaf_adv330B0Span2p50_1_3_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p50_1_4_valid,⟨leaf_adv330B0Span2p50_1_5_valid,leaf_adv330B0Span2p50_1_6_valid⟩⟩,⟨leaf_adv330B0Span2p50_1_7_valid,⟨leaf_adv330B0Span2p50_1_8_valid,leaf_adv330B0Span2p50_1_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p50_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p50_1.orders model_adv330B0Span2p50_1.signs := by
    simpa only [model_adv330B0Span2p50_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p50_1.orders model_adv330B0Span2p50_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p50_1.orders model_adv330B0Span2p50_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p50_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p50_0_3_valid
    · exact cap_adv330B0Span2p50_0_4_valid
    · exact cap_adv330B0Span2p50_0_0_valid
    · exact cap_adv330B0Span2p50_0_7_valid
    · exact cap_adv330B0Span2p50_0_2_valid
    · exact cap_adv330B0Span2p50_0_5_valid
  have hExtra : model_adv330B0Span2p50_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p50_1.extra.bound := by
    simp only [model_adv330B0Span2p50_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p50_1.signs i (model_adv330B0Span2p50_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p50_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p50_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p50_1 valid_adv330B0Span2p50_1
private def model_adv330B0Span2p50_2 : ChartReplay 64 33 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 103429953107132807090017103064277828195082688526475957690513776549799535745708369213968013553630873097931374354140742866993800086111714539043064457106697927842903227901056785844975079264092050233089028576417861651057634351933834704619137340815119981880421153986154897880432007741055198714094117376516103231825898376212280281131889102208464919127769580932451406341503364915586579640803794843738237673271919902409055251044231390017438662866096760359287542977696803053673066769777045031709981153925809603492865086833197886746820255714622811065973889411715017397247241054100008246131731151777776391870938018545345768169004480432695758777880047007054620061936255083344967979922417172517615781246635245303755417634928922829211350697978873645490232814393592909477942664793783374252886432979577009623592409913269639767930793275204084417026175010732158493390056124 j.val
  caps := ![cap_adv330B0Span2p50_0_3,cap_adv330B0Span2p50_0_4,cap_adv330B0Span2p50_0_7,cap_adv330B0Span2p50_0_0,cap_adv330B0Span2p50_0_2,cap_adv330B0Span2p50_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p50_2_0 : ReplayLeaf 33 6 := (decodeReplayLeaf 13 75139234386767188004746841816339802768094247736088791947015406127068323323200880720686791747309443876077282034749265256704711185844267230450431113161440464252987484813267625248864602282138092142071937 (-1999059772361649102939/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_2_1 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 2016670092242811778182171950647136671496996115917807686403571823150692685039424737938701716556852271717799374848673954314549242570595653403698224221401211798864978084066852947026725622005408018416640814869280264046727337809652874233878349952516225 (-1978003333071720417/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_2_2 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 1692378060642652028283924355196763939390761663714006908395187020466453602935499836778322231989173831054990660043114680364226315133872382831103387851748632965691711364869367572258293017807473382588659878687222332119693798686201591390863027700846721 (-63019299208463297259/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_2_3 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 1225378773012812200222955917939069836267215360854549782416930524842636597282433319402592647982537365843445600706790672092787566935153035790559941681202256077113274654115637024988256279095159173942570484638088064837709695230739184772930812016959617 (-1002087862724087842047/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_2_4 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 1914095557377055485128794147230368168057558112951419737090000995728945615962759765868156683948127718161418192059053688579661998623937837991088203084126579528250250665631463927609641095865931111494274686807575728150346414504264587078819839837823105 (-39453686981474349/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_2_5 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 1697043717225814633108610394326932217820855706155499592462240417149620950765254255492675099947088300194497690434804686918447353350977063770314763299854191745344499030328000305865162342259042423991790440096231159430462015342277172118025174625091713 (-2016689531060175629589/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_2_6 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 977233382481631021171787759392661234325384920416149009287447498543893947673845955313879415975141668299051910264792959893755793655602740769257027780737451856679171967360233882516794548450492971181005324428963769308868148218887311875445266364088449 (-125272107176140554627/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_2_7 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 2150822233661244072542411493577603273669734281958485124773909479076335754088531343254249583679490354596342521775241626881419764432204780956498944138408788546793248200563151005071590037688454156878842292283722454088388271399571089702353241409433729 (-255751321526953841967/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_2_8 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 2220629077679641973900657717047626219149310430240164459207483296263035631080895118347203342378135514548968115641234828772039983322232707755131907187709657785901000889367760058910922309125415608659282627851906208305907656694372724794905497931317377 (-203411025578384611899/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p50_2_9 : ReplayLeaf 33 6 := (decodeReplayLeaf 11 131951542480525948122704604791149395350291169304815048838789202035540888263541618001709617289702563600952996881825839912241535113422164878433723652837695980189388014082 (-523993676478827568243/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p50_2 : ChartTree 33 6 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_adv330B0Span2p50_2_0)
      (.split 1 true
        (.leaf leaf_adv330B0Span2p50_2_1)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p50_2_2)
          (.leaf leaf_adv330B0Span2p50_2_3))))
    (.split 1 false
      (.split 2 true
        (.leaf leaf_adv330B0Span2p50_2_4)
        (.split 1 true
          (.leaf leaf_adv330B0Span2p50_2_5)
          (.leaf leaf_adv330B0Span2p50_2_6)))
      (.split 1 true
        (.leaf leaf_adv330B0Span2p50_2_7)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p50_2_8)
          (.leaf leaf_adv330B0Span2p50_2_9))))

private theorem support_adv330B0Span2p50_2 : ∀ j, ((model_adv330B0Span2p50_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p50_2_0_valid : leaf_adv330B0Span2p50_2_0.Valid model_adv330B0Span2p50_2 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) leaf_adv330B0Span2p50_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_2_1_valid : leaf_adv330B0Span2p50_2_1.Valid model_adv330B0Span2p50_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p50_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_2_2_valid : leaf_adv330B0Span2p50_2_2.Valid model_adv330B0Span2p50_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv330B0Span2p50_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_2_3_valid : leaf_adv330B0Span2p50_2_3.Valid model_adv330B0Span2p50_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p50_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_2_4_valid : leaf_adv330B0Span2p50_2_4.Valid model_adv330B0Span2p50_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_adv330B0Span2p50_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_2_5_valid : leaf_adv330B0Span2p50_2_5.Valid model_adv330B0Span2p50_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv330B0Span2p50_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_2_6_valid : leaf_adv330B0Span2p50_2_6.Valid model_adv330B0Span2p50_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv330B0Span2p50_2_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_2_7_valid : leaf_adv330B0Span2p50_2_7.Valid model_adv330B0Span2p50_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p50_2_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_2_8_valid : leaf_adv330B0Span2p50_2_8.Valid model_adv330B0Span2p50_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv330B0Span2p50_2_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p50_2_9_valid : leaf_adv330B0Span2p50_2_9.Valid model_adv330B0Span2p50_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p50_2_9 (by decide +kernel)

private theorem valid_adv330B0Span2p50_2 : tree_adv330B0Span2p50_2.Valid model_adv330B0Span2p50_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p50_2_0_valid,⟨leaf_adv330B0Span2p50_2_1_valid,⟨leaf_adv330B0Span2p50_2_2_valid,leaf_adv330B0Span2p50_2_3_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p50_2_4_valid,⟨leaf_adv330B0Span2p50_2_5_valid,leaf_adv330B0Span2p50_2_6_valid⟩⟩,⟨leaf_adv330B0Span2p50_2_7_valid,⟨leaf_adv330B0Span2p50_2_8_valid,leaf_adv330B0Span2p50_2_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p50_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p50_2.orders model_adv330B0Span2p50_2.signs := by
    simpa only [model_adv330B0Span2p50_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p50_2.orders model_adv330B0Span2p50_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p50_2.orders model_adv330B0Span2p50_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p50_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p50_0_3_valid
    · exact cap_adv330B0Span2p50_0_4_valid
    · exact cap_adv330B0Span2p50_0_7_valid
    · exact cap_adv330B0Span2p50_0_0_valid
    · exact cap_adv330B0Span2p50_0_2_valid
    · exact cap_adv330B0Span2p50_0_5_valid
  have hExtra : model_adv330B0Span2p50_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p50_2.extra.bound := by
    simp only [model_adv330B0Span2p50_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p50_2.signs i (model_adv330B0Span2p50_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p50_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p50_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p50_2 valid_adv330B0Span2p50_2

private def model_adv330B0Span2p50_3 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p50_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29491611312583478308571666300036515241460814812283200846747317880101178515814539548504944952769300318283233977689364036671654947713186566047801198047722292575489479162777571454207111445190303364288512 (-978121976634042933/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p50_3 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p50_3_0

private theorem support_adv330B0Span2p50_3 : ∀ j, ((model_adv330B0Span2p50_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p50_3_0_valid : leaf_adv330B0Span2p50_3_0.Valid model_adv330B0Span2p50_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p50_3_0 (by decide +kernel)

private theorem valid_adv330B0Span2p50_3 : tree_adv330B0Span2p50_3.Valid model_adv330B0Span2p50_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p50_3_0_valid

theorem middlePrimal_replay_adv330B0Span2p50_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p50_3.orders model_adv330B0Span2p50_3.signs := by
    simpa only [model_adv330B0Span2p50_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p50_3.orders model_adv330B0Span2p50_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p50_3.orders model_adv330B0Span2p50_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p50_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p50_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p50_3.extra.bound := by
    simp only [model_adv330B0Span2p50_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p50_3.signs i (model_adv330B0Span2p50_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p50_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p50_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p50_3 valid_adv330B0Span2p50_3

private def model_adv330B0Span2p50_4 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p50_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 108788402200733776927645845034550407176866663081627334515151684770705741199237251449748352785993842222560826334180556008978618007991108282231402470814194542774086958642362419888989494402719816226120453828565889748992 (-2067358760402705294121/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p50_4 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p50_4_0

private theorem support_adv330B0Span2p50_4 : ∀ j, ((model_adv330B0Span2p50_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p50_4_0_valid : leaf_adv330B0Span2p50_4_0.Valid model_adv330B0Span2p50_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p50_4_0 (by decide +kernel)

private theorem valid_adv330B0Span2p50_4 : tree_adv330B0Span2p50_4.Valid model_adv330B0Span2p50_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p50_4_0_valid

theorem middlePrimal_replay_adv330B0Span2p50_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p50_4.orders model_adv330B0Span2p50_4.signs := by
    simpa only [model_adv330B0Span2p50_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p50_4.orders model_adv330B0Span2p50_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p50_4.orders model_adv330B0Span2p50_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p50_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p50_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p50_4.extra.bound := by
    simp only [model_adv330B0Span2p50_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p50_4.signs i (model_adv330B0Span2p50_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p50_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p50_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p50_4 valid_adv330B0Span2p50_4

private def model_adv330B0Span2p50_5 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p50_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2221163664899253262344945038019466589409452119283970183569402954003970633091194049983597071442956765286819119855350723808620973967277177417114018946612788995518994342175134309011187245051435194157250282047111275394809692441439767107102650340061184 (-471468596611848759561/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p50_5 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p50_5_0

private theorem support_adv330B0Span2p50_5 : ∀ j, ((model_adv330B0Span2p50_5.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p50_5_0_valid : leaf_adv330B0Span2p50_5_0.Valid model_adv330B0Span2p50_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p50_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p50_5_0 (by decide +kernel)

private theorem valid_adv330B0Span2p50_5 : tree_adv330B0Span2p50_5.Valid model_adv330B0Span2p50_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p50_5_0_valid

theorem middlePrimal_replay_adv330B0Span2p50_5 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p50_5.orders model_adv330B0Span2p50_5.signs := by
    simpa only [model_adv330B0Span2p50_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p50_5.orders model_adv330B0Span2p50_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p50_5.orders model_adv330B0Span2p50_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p50_5.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p50_5.extra.eval (chartPoint p X)≤model_adv330B0Span2p50_5.extra.bound := by
    simp only [model_adv330B0Span2p50_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p50_5.signs i (model_adv330B0Span2p50_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p50_5 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p50_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p50_5 valid_adv330B0Span2p50_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p50_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p50_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p50_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p50_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p50_4 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p50_5 p ha hb X h

#print axioms solution
