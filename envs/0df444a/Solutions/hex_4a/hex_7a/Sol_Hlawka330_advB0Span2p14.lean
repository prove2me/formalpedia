-- Prove2me | solution 1 for Hlawka330.advB0Span2p14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:22:28.817944+00:00
-- url     : https://prove2.me/submissions/e80f9e44-3dae-4841-850d-64f58b171d05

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
private def cap_adv330B0Span2p14_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p14_0_0_valid : cap_adv330B0Span2p14_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p14_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p14_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p14_0_1_valid : cap_adv330B0Span2p14_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p14_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p14_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p14_0_2_valid : cap_adv330B0Span2p14_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p14_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p14_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p14_0_3_valid : cap_adv330B0Span2p14_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p14_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p14_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p14_0_4_valid : cap_adv330B0Span2p14_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p14_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p14_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p14_0_5_valid : cap_adv330B0Span2p14_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p14_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p14_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p14_0_6_valid : cap_adv330B0Span2p14_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p14_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p14_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p14_0_7_valid : cap_adv330B0Span2p14_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p14_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p14_0 : ChartReplay 64 37 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3453673035919647287652914129282240880614146018611936752748078853065948452364422062879324076226254366162653997233719256900850997686489260926290638922888891301613669098090283055221991257368998422580472455929976652968044551143079053754103682653404511384437543537061883264033742464958883894117305524639881636009761133872047728784477929550927137978484983132914350471606963374234930706306096744521564489303314100845830103813730164866043591711670379638488376262318571602015897044674178950504333698786276659226053543254444218398683225844384224046913699411491848091535298179720575505560568282059727145746869773183731727264780668705308813082520595242551928171589211203533936079362984213579381842866342875183728415046419985123886533264939536118252362186545326218501022448744199836783029495183215306391735528127925230429637479598269357674627025993521524724190640396365744765232621035812374804110100162812503639291388873131798200339942693545850647299341388474547685223402 j.val
  caps := ![cap_adv330B0Span2p14_0_0,cap_adv330B0Span2p14_0_1,cap_adv330B0Span2p14_0_2,cap_adv330B0Span2p14_0_3,cap_adv330B0Span2p14_0_4,cap_adv330B0Span2p14_0_5,cap_adv330B0Span2p14_0_6,cap_adv330B0Span2p14_0_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p14_0_0 : ReplayLeaf 37 8 := (decodeReplayLeaf 12 2662330496496940448499183794471463428081156914829877638161552553440107968975148548091593254709850686801396507983575477650856030259813515877565740625197801414574304855224730777192399104 (-16417691626129864959/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p14_0_1 : ReplayLeaf 37 8 := (decodeReplayLeaf 16 1242502364311104802208246440804088424310262060826999315616090919497536779728778591685010262712753671542688618377055049457261159200136626389727803499977863257113946974252398361956029891825293124649042632822738724418926340181229660064115238302286080 (-2000861295472854990381/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p14_0_2 : ReplayLeaf 37 8 := (decodeReplayLeaf 16 724773239626817297236157261621195165611316200856992773417222925003205499749058301162119964994338263186457374787574807166667423575485773045175892240484363753824866406512221087458172990239687307350830047650687751131744373693644339063967843370250499 (-522056904930737601627/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p14_0_3 : ReplayLeaf 37 8 := (decodeReplayLeaf 16 848150911598971245379969609364547620943768382469660526278669670546073735598731758942635832579970370924696817368290800049567363995612919051436908148369587788288437988071513284777029223856584219180067839781897417567068881966916257376114827196244098 (-2051310159529469860293/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p14_0_4 : ReplayLeaf 37 8 := (decodeReplayLeaf 16 1814705702670147339987005343659583892871686820465015386901910577411194534259457662042817764301865049497138797358814864825779755646827661365311323472737332088985085369602430480358065661723675486148837412701520161385662749307068628244035670502441216 (-403104181410935181/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p14_0_5 : ReplayLeaf 37 8 := (decodeReplayLeaf 16 764077329762799722291558897688500452477285839128617541171549071204664423542409016328334227862632038422496031199044097794090199593682117742004571822158126925700444908144316324542847878907620541381306532624622146469268042185563672781409564002074752 (-510430908693252919701/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p14_0_6 : ReplayLeaf 37 8 := (decodeReplayLeaf 16 1547982156004777300307551431105045695409439876116130378990165594015828092317607537716866054141896189906418776799440595432404356057155502325340883592122734676084976845751888311626467286741355300049519628111890057509686176279314126060624762751586434 (-200025322034631789753/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p14_0_7 : ReplayLeaf 37 8 := (decodeReplayLeaf 16 1975735646531058228603178459226674907480857404609189129930802277329124279424340279759265248052513371443996801455128081327943621054708301969456561771833221384248001041964601784074497939767309908218936223269006842946077575039340430487500201295773957 (-20147639129490561/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p14_0_8 : ReplayLeaf 37 8 := (decodeReplayLeaf 16 1422993637608455083414913808574603243943223425257493906588593204648111538586668105179399297488572167632192297947494292562968375192511593005253365843879782847254908988637579952119808846268886010082527841587782951646969042682930076063803434360533255 (-2022308174579095955913/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p14_0_9 : ReplayLeaf 37 8 := (decodeReplayLeaf 16 1142885771066547982224072877587441952765370222986472306415940337144427670063236399520227105470394942737914343876375885626268710230828227647476962357338604714871155291601985520739161351464723538703837491361988787453650772055724606299747514316660866 (-505633212457323871743/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p14_0_10 : ReplayLeaf 37 8 := (decodeReplayLeaf 16 1702009512599250715723066785388336593222165416248958054223527597963220503993213138322778645451806784323609881623768756547152388208531395224520362608358095237596913934584433035243065114604421607044048443926739301976265421969377508018657531154551045 (-1036288274952830462313/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p14_0 : ChartTree 37 8 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B0Span2p14_0_0)
          (.leaf leaf_adv330B0Span2p14_0_1))
        (.leaf leaf_adv330B0Span2p14_0_2))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B0Span2p14_0_3)
          (.leaf leaf_adv330B0Span2p14_0_4))
        (.leaf leaf_adv330B0Span2p14_0_5)))
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p14_0_6)
          (.leaf leaf_adv330B0Span2p14_0_7))
        (.leaf leaf_adv330B0Span2p14_0_8))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p14_0_9)
        (.leaf leaf_adv330B0Span2p14_0_10)))

private theorem support_adv330B0Span2p14_0 : ∀ j, ((model_adv330B0Span2p14_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p14_0_0_valid : leaf_adv330B0Span2p14_0_0.Valid model_adv330B0Span2p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p14_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p14_0_1_valid : leaf_adv330B0Span2p14_0_1.Valid model_adv330B0Span2p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p14_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p14_0_2_valid : leaf_adv330B0Span2p14_0_2.Valid model_adv330B0Span2p14_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p14_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p14_0_3_valid : leaf_adv330B0Span2p14_0_3.Valid model_adv330B0Span2p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p14_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p14_0_4_valid : leaf_adv330B0Span2p14_0_4.Valid model_adv330B0Span2p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p14_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p14_0_5_valid : leaf_adv330B0Span2p14_0_5.Valid model_adv330B0Span2p14_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p14_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p14_0_6_valid : leaf_adv330B0Span2p14_0_6.Valid model_adv330B0Span2p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p14_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p14_0_7_valid : leaf_adv330B0Span2p14_0_7.Valid model_adv330B0Span2p14_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p14_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p14_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p14_0_8_valid : leaf_adv330B0Span2p14_0_8.Valid model_adv330B0Span2p14_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p14_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p14_0_9_valid : leaf_adv330B0Span2p14_0_9.Valid model_adv330B0Span2p14_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p14_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p14_0_10_valid : leaf_adv330B0Span2p14_0_10.Valid model_adv330B0Span2p14_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p14_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p14_0_10 (by decide +kernel)

private theorem valid_adv330B0Span2p14_0 : tree_adv330B0Span2p14_0.Valid model_adv330B0Span2p14_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p14_0_0_valid,leaf_adv330B0Span2p14_0_1_valid⟩,leaf_adv330B0Span2p14_0_2_valid⟩,⟨⟨leaf_adv330B0Span2p14_0_3_valid,leaf_adv330B0Span2p14_0_4_valid⟩,leaf_adv330B0Span2p14_0_5_valid⟩⟩,⟨⟨⟨leaf_adv330B0Span2p14_0_6_valid,leaf_adv330B0Span2p14_0_7_valid⟩,leaf_adv330B0Span2p14_0_8_valid⟩,⟨leaf_adv330B0Span2p14_0_9_valid,leaf_adv330B0Span2p14_0_10_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p14_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p14_0.orders model_adv330B0Span2p14_0.signs := by
    simpa only [model_adv330B0Span2p14_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p14_0.orders model_adv330B0Span2p14_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p14_0.orders model_adv330B0Span2p14_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p14_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p14_0_0_valid
    · exact cap_adv330B0Span2p14_0_1_valid
    · exact cap_adv330B0Span2p14_0_2_valid
    · exact cap_adv330B0Span2p14_0_3_valid
    · exact cap_adv330B0Span2p14_0_4_valid
    · exact cap_adv330B0Span2p14_0_5_valid
    · exact cap_adv330B0Span2p14_0_6_valid
    · exact cap_adv330B0Span2p14_0_7_valid
  have hExtra : model_adv330B0Span2p14_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p14_0.extra.bound := by
    simp only [model_adv330B0Span2p14_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p14_0.signs i (model_adv330B0Span2p14_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p14_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p14_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p14_0 valid_adv330B0Span2p14_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p14_0 p ha hb X h

#print axioms solution
