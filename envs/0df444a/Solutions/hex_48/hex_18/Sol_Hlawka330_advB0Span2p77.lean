-- Prove2me | solution 1 for Hlawka330.advB0Span2p77
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:28:28.886314+00:00
-- url     : https://prove2.me/submissions/7f047fd9-10c3-45e6-81ad-84d8ce496109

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
private def cap_adv330B0Span2p77_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p77_0_0_valid : cap_adv330B0Span2p77_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p77_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p77_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p77_0_1_valid : cap_adv330B0Span2p77_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p77_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p77_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p77_0_2_valid : cap_adv330B0Span2p77_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p77_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p77_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p77_0_3_valid : cap_adv330B0Span2p77_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p77_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p77_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p77_0_4_valid : cap_adv330B0Span2p77_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p77_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p77_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p77_0_5_valid : cap_adv330B0Span2p77_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p77_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p77_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p77_0_6_valid : cap_adv330B0Span2p77_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p77_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p77_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p77_0_7_valid : cap_adv330B0Span2p77_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p77_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p77_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p77_0_8_valid : cap_adv330B0Span2p77_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p77_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p77_0 : ChartReplay 64 93 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 13112674507616931316593686495634679830169379363806328290015532162819333509184056942349018468264062997128450960768300164991943061299037794015753442842949748192531361789237846743932817304513252281056085834936840742465081049835605818955261849685631787332727645364715550808550564127851707765471020435054433365018147994125846933831306502389447159200031800996918911011892102750988814951001471334450392989074431867443854913918562273278815463921236558804761718323291768329524292441961001229564352532686621337661464194755922920154648647731035744922774295106669085994246401765172626821872231228006966154583947184363321130330138745446016819948045547452881702053456116080122046655162662077671849430285468490039233133890273219765824033656069033141913878530772571410051243972461810659070216193459595925934059225188510589971770142492408507262152263655927203576672616030779221937105047229635239816320758187693050145771244714240395489016485154583245747811191836425850786401486856807362293060704314245416394834595935750825950431706348152818279239914227404947109201747074766262733033644749470509285264523947504508001285050054979456435493537419261569503966957047721241190278706712489120923496715671662827372632041269013440886074229436098875096326356418378329530397571232112367259427942437708085975514740910896565504176286384701870565506914959338056933017956642319992682621268781901876255427782091882973248447656198639681368143662932755584632399709868276619309030489022189259716174221543537844752280899982522893547891901313123556053927191718054720387930810262039146291510675639456797555774051897386273409306064563524376641676799418373695565542186272937335125642765096681550365651442881875144399982452698457735877278042452841217634462717096517390194636977480468157549138408564676629137761078190986315804570116064379421704090392205895544421789784998931121190045303301425962562645911661084541981307055888439081844739976710536306271972204828444018257815855406691076497359762565280163505892121045619846562853007258885361789863523406863596026148522620158790822990335453062825928964113996290529208395406501109417246385266600436504162462755362774896398421996848139280725523620483281542477740730425726945806259725135027198349328106433712214227317053951983933284125175821410001231333961691359284990242565180097714752168162174838181738140905129144507923260020002804808291726099795978186966282212526256308504576724501964194120150054265179065 j.val
  caps := ![cap_adv330B0Span2p77_0_0,cap_adv330B0Span2p77_0_1,cap_adv330B0Span2p77_0_2,cap_adv330B0Span2p77_0_3,cap_adv330B0Span2p77_0_4,cap_adv330B0Span2p77_0_5,cap_adv330B0Span2p77_0_6,cap_adv330B0Span2p77_0_7,cap_adv330B0Span2p77_0_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p77_0_0 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 473731508467147772832716024116261031555305268626918828402291607768885699303964281193165265963993893404204800099489156739892413416886809976435466011968620253078506192656800554407532745523478359712173416131137005353290525166295358301535832872485120 (-516587761420683453357/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_1 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 478437381512358373020436127138948690132734474439876255015673161712816386948091986166410275649646649000761609245564349807557598780122064376014497881905249527365940711896288174721663787954066081091990896116903945865486878864471546654231718801867010 (-416764389165443319981/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_2 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3516134993107432502373985999664009886515747870381218975223415360804183364454145897773736118851459281759724440032041241980672405366734638880654157833823711281709875909842334014575917294596036642110461921668824144202532673204551080162059068654313602 (-2063548816170904857/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_3 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 2507015609124183546848054071625980381469234169748110520291628631234806264043868800309277156060197088409575289884034331494259803809880337695076499905436020925907195929592733979431860230486095973369362509393194664272311382736926718448521222045667458 (-2046212862429461517/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_4 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 2379302946362716176186986210059490602474938794483808549758568776174162643615086432031084908612424981481863093146138953675018931997747529753542025185637505451396378568943657900988403103279579055036281042724690573808948404189831544930669085538205826 (-405781628443173153/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_5 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 428420032218836527117982153036722563259360267618550759325957906030541308054885015681410197535482012963514457352741106889391680352293168300334706014980525145892974807559415562859779147550321066991083979356875426809989069849254454237079256520884480 (-1028631139659006213/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_6 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 2344648233477784434182661344333890229522971637519507147091603959247663343342978779125970434897981290675723094710333475627731179451458769470290176710831855782683384590783091182970618305848204631004389675573438874754413577482755589012401949444980866 (-16208499775470593319/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_7 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 2474075487591100320839662891117906951388815903487461322611706403355793898710384046629454478730399995722172822532685546458823571438780996353055004611594663227390254730528303369262267162125882135900268992391512704316768229441134355987463214597148929 (-1045610406894588652299/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_8 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3512034164231211296963037266360409756626397620799180435216476277569601195394196054182331392824660469715638193621984752346576638766377727787159786707235926409610027512021967722694886408033727371704067340550281621905510770582314867249257245584490626 (-4045045715134773/1000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_9 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 2442747879485793211689427386488375597237050270363169140854804841651539513058904161361369067031067323302182122128247114506563691899221279461026530418195149946958975055197165654641825643025600957642995713699757465135485257043899641758155114213966083 (-82376405813926323/20000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_10 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 2474690559828670738551762434186708919998442517936585654141128847288907643978439946856592486120772442370246630866947513632118859402023682671891967672250572756351573153962008883880959695558074342981083393888326029047806495729888211037624167705411714 (-12967061333291071791/3125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_11 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 2148430786750595656103828048921058254573327542154644585780416127494333672982635101374494819316849676792945213500793767044848022962438912044573734989685688103496917729342175056042096876264519346295564051899847908728020727034666584491270919066837252 (-207105760133088132489/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_12 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3204992989236059285870673777396577937260937390097697383504085992761561789860347865937161898508127133856189888921319067018927660547863089526112920255717284018514417173123709250045382878724789989413092415072767491378620188619571789867017046122668162 (-104458210908969587427/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_13 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 2524205880566804868665289878630295600513978231858438226045331165055125264550970315960476850717534298687842454143511102667039964324145056627370360287218259371791132979536268972823114010855882813057965083976919559249077684571006418328426419272712711 (-1022170816052730177/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_14 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 1450815511078743071310238678096303411365631471161098977992207572076558635671484835487643791682149523353500698655662992840746158158332218573863148230523783580031719123073175560299503499685770776375093768183185963572127888716108794634658137658871941 (-517305040612269081/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_15 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 2165691619330321161626981149363164589259510044832804557127339335705811372899064694363256981823599613106479147337853616975403242945439306141820633606576125502458027886803014571874341744223634707205423689879084576736834141789686152486124089214054530 (-520585811688343763901/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_0_16 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 1508407021500869176179848548708844037724780054568661689407293601625987664662908908391667165781818523463943190096602982928961723016522597049812507132331960558024722688546958313297435221990694621781655956172166128817306777993122054038082396092531207 (-2072555106510766747581/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p77_0 : ChartTree 93 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv330B0Span2p77_0_0)
            (.leaf leaf_adv330B0Span2p77_0_1))
          (.split 2 false
            (.leaf leaf_adv330B0Span2p77_0_2)
            (.split 0 false
              (.leaf leaf_adv330B0Span2p77_0_3)
              (.leaf leaf_adv330B0Span2p77_0_4))))
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv330B0Span2p77_0_5)
            (.leaf leaf_adv330B0Span2p77_0_6))
          (.leaf leaf_adv330B0Span2p77_0_7)))
      (.split 2 true
        (.split 2 false
          (.leaf leaf_adv330B0Span2p77_0_8)
          (.leaf leaf_adv330B0Span2p77_0_9))
        (.leaf leaf_adv330B0Span2p77_0_10)))
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv330B0Span2p77_0_11)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p77_0_12)
          (.leaf leaf_adv330B0Span2p77_0_13)))
      (.split 1 false
        (.leaf leaf_adv330B0Span2p77_0_14)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p77_0_15)
          (.leaf leaf_adv330B0Span2p77_0_16))))

private theorem support_adv330B0Span2p77_0 : ∀ j, ((model_adv330B0Span2p77_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p77_0_0_valid : leaf_adv330B0Span2p77_0_0.Valid model_adv330B0Span2p77_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p77_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_1_valid : leaf_adv330B0Span2p77_0_1.Valid model_adv330B0Span2p77_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p77_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_2_valid : leaf_adv330B0Span2p77_0_2.Valid model_adv330B0Span2p77_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_adv330B0Span2p77_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_3_valid : leaf_adv330B0Span2p77_0_3.Valid model_adv330B0Span2p77_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_adv330B0Span2p77_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_4_valid : leaf_adv330B0Span2p77_0_4.Valid model_adv330B0Span2p77_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_adv330B0Span2p77_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_5_valid : leaf_adv330B0Span2p77_0_5.Valid model_adv330B0Span2p77_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p77_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_6_valid : leaf_adv330B0Span2p77_0_6.Valid model_adv330B0Span2p77_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p77_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_7_valid : leaf_adv330B0Span2p77_0_7.Valid model_adv330B0Span2p77_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_adv330B0Span2p77_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_8_valid : leaf_adv330B0Span2p77_0_8.Valid model_adv330B0Span2p77_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p77_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_9_valid : leaf_adv330B0Span2p77_0_9.Valid model_adv330B0Span2p77_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p77_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_10_valid : leaf_adv330B0Span2p77_0_10.Valid model_adv330B0Span2p77_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_adv330B0Span2p77_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_11_valid : leaf_adv330B0Span2p77_0_11.Valid model_adv330B0Span2p77_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) leaf_adv330B0Span2p77_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_12_valid : leaf_adv330B0Span2p77_0_12.Valid model_adv330B0Span2p77_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) leaf_adv330B0Span2p77_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_13_valid : leaf_adv330B0Span2p77_0_13.Valid model_adv330B0Span2p77_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p77_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_14_valid : leaf_adv330B0Span2p77_0_14.Valid model_adv330B0Span2p77_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) leaf_adv330B0Span2p77_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_15_valid : leaf_adv330B0Span2p77_0_15.Valid model_adv330B0Span2p77_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv330B0Span2p77_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_0_16_valid : leaf_adv330B0Span2p77_0_16.Valid model_adv330B0Span2p77_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p77_0_16 (by decide +kernel)

private theorem valid_adv330B0Span2p77_0 : tree_adv330B0Span2p77_0.Valid model_adv330B0Span2p77_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B0Span2p77_0_0_valid,leaf_adv330B0Span2p77_0_1_valid⟩,⟨leaf_adv330B0Span2p77_0_2_valid,⟨leaf_adv330B0Span2p77_0_3_valid,leaf_adv330B0Span2p77_0_4_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p77_0_5_valid,leaf_adv330B0Span2p77_0_6_valid⟩,leaf_adv330B0Span2p77_0_7_valid⟩⟩,⟨⟨leaf_adv330B0Span2p77_0_8_valid,leaf_adv330B0Span2p77_0_9_valid⟩,leaf_adv330B0Span2p77_0_10_valid⟩⟩,⟨⟨leaf_adv330B0Span2p77_0_11_valid,⟨leaf_adv330B0Span2p77_0_12_valid,leaf_adv330B0Span2p77_0_13_valid⟩⟩,⟨leaf_adv330B0Span2p77_0_14_valid,⟨leaf_adv330B0Span2p77_0_15_valid,leaf_adv330B0Span2p77_0_16_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p77_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p77_0.orders model_adv330B0Span2p77_0.signs := by
    simpa only [model_adv330B0Span2p77_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p77_0.orders model_adv330B0Span2p77_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p77_0.orders model_adv330B0Span2p77_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p77_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p77_0_0_valid
    · exact cap_adv330B0Span2p77_0_1_valid
    · exact cap_adv330B0Span2p77_0_2_valid
    · exact cap_adv330B0Span2p77_0_3_valid
    · exact cap_adv330B0Span2p77_0_4_valid
    · exact cap_adv330B0Span2p77_0_5_valid
    · exact cap_adv330B0Span2p77_0_6_valid
    · exact cap_adv330B0Span2p77_0_7_valid
    · exact cap_adv330B0Span2p77_0_8_valid
  have hExtra : model_adv330B0Span2p77_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p77_0.extra.bound := by
    simp only [model_adv330B0Span2p77_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p77_0.signs i (model_adv330B0Span2p77_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p77_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p77_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p77_0 valid_adv330B0Span2p77_0
private def model_adv330B0Span2p77_1 : ChartReplay 64 20 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 26483462016332877572283810164378278673890814204778851626064667652854961610925511828714946116663921232410500325802384594982403864599507446398651692425712101345985615196381132954420162632384558971083871874066887066345954098205505164843430625234723294815289018992589928019848866554530408023919169257444131467498932226150973381810759812131040994118682003186106122456003965579954181131020640428933191155728557515657200785153642313756955935556637891598197291420898088386504754281677402076384510870437388330683126670461209297 j.val
  caps := ![cap_adv330B0Span2p77_0_0,cap_adv330B0Span2p77_0_2,cap_adv330B0Span2p77_0_5,cap_adv330B0Span2p77_0_8,cap_adv330B0Span2p77_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p77_1_0 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 1407399313745252866154404876135217671967665862755109956207832507141359541003897140045110552511597090455706154079193173460925285375734065653221381224333050083989783754062478919793955910826373495594685217561721349486891843578371293695936932034388098 (-2051480810588097220851/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_1_1 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 1139261809410002656439207228010184534488314203798235397435246102928578048601400955268444240013691136763170015615278433994524777827522952284639654555533409744961740913141833436665876989098125451439896120064549915998861426736048422421809774910337154 (-2049811785831931442031/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_1_2 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 3162513465601869129593761935980572038192928984594532298891654728188277304440521526237991912194339901865483648442116636223969886110023407910745138305252865818807659734877077312056054571899011040144633889253844997183307781725617072755819170544627842 (-1005041966690875201491/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_1_3 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 3616522731802380231401006573185314123688784291497070857016547873072735375363794178959786032586628626591094166698089369293594510485773064612103083315224839245597538332854189952717999106245299996656210453784816957357823669619454608961447037303013506 (-1041348056014591617/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_1_4 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 2391561101114173011928348619878764930480299474746058180604990296990177923389158837954097114951273551982907652154758547490613030876081853788500994503679012010848100796051651930697709208070935120032634972703003366055446924736899030029340339777732868 (-81501199546845771273/20000000000000000000:ℚ) true)

private def tree_adv330B0Span2p77_1 : ChartTree 20 5 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p77_1_0)
          (.leaf leaf_adv330B0Span2p77_1_1))
        (.leaf leaf_adv330B0Span2p77_1_2))
      (.leaf leaf_adv330B0Span2p77_1_3))
    (.leaf leaf_adv330B0Span2p77_1_4)

private theorem support_adv330B0Span2p77_1 : ∀ j, ((model_adv330B0Span2p77_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p77_1_0_valid : leaf_adv330B0Span2p77_1_0.Valid model_adv330B0Span2p77_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p77_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_1_1_valid : leaf_adv330B0Span2p77_1_1.Valid model_adv330B0Span2p77_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p77_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_1_2_valid : leaf_adv330B0Span2p77_1_2.Valid model_adv330B0Span2p77_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p77_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_1_3_valid : leaf_adv330B0Span2p77_1_3.Valid model_adv330B0Span2p77_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p77_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_1_4_valid : leaf_adv330B0Span2p77_1_4.Valid model_adv330B0Span2p77_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p77_1_4 (by decide +kernel)

private theorem valid_adv330B0Span2p77_1 : tree_adv330B0Span2p77_1.Valid model_adv330B0Span2p77_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p77_1_0_valid,leaf_adv330B0Span2p77_1_1_valid⟩,leaf_adv330B0Span2p77_1_2_valid⟩,leaf_adv330B0Span2p77_1_3_valid⟩,leaf_adv330B0Span2p77_1_4_valid⟩

theorem middlePrimal_replay_adv330B0Span2p77_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p77_1.orders model_adv330B0Span2p77_1.signs := by
    simpa only [model_adv330B0Span2p77_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p77_1.orders model_adv330B0Span2p77_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p77_1.orders model_adv330B0Span2p77_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p77_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p77_0_0_valid
    · exact cap_adv330B0Span2p77_0_2_valid
    · exact cap_adv330B0Span2p77_0_5_valid
    · exact cap_adv330B0Span2p77_0_8_valid
    · exact cap_adv330B0Span2p77_0_3_valid
  have hExtra : model_adv330B0Span2p77_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p77_1.extra.bound := by
    simp only [model_adv330B0Span2p77_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p77_1.signs i (model_adv330B0Span2p77_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p77_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p77_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p77_1 valid_adv330B0Span2p77_1
private def model_adv330B0Span2p77_2 : ChartReplay 64 16 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 269685246849410861309837321303327235451411621653398702389697547685163581805033517447233155246704326355213109294762529617914745499259388841243881022642476256708700490471222681849567701991252993206706556183401835922012006629376764715066257764131162451350837147162461296586550846861962541302160728198634608931525810460927071547934612315469782210026781509491209277871167442407691161409048857895959998514751562117913165 j.val
  caps := ![cap_adv330B0Span2p77_0_0,cap_adv330B0Span2p77_0_6,cap_adv330B0Span2p77_0_2,cap_adv330B0Span2p77_0_4,cap_adv330B0Span2p77_0_3,cap_adv330B0Span2p77_0_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p77_2_0 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 3413313429144484190602866695305069317556302992477363088394794156114804969122851432039105892001806940345757669021137544596529146071691378069612047426558173672870216170960219934200339009140684527296389227866176991324079705129788281460248391801118850 (-522881427443837823/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_2_1 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 3206524705082699783204027706067614329773482167334717054851021557203599975743753458309123207547661621515359952084563026579313398149398106482491080856887951897490836624029456024624388974700873712020443709305032087367565354145861274153789531534372994 (-2048843201684956522797/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_2_2 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 3056012173502294448603294842989336609503600554367681946604649901649366777249088787172673070312513170726303091634682352719407211222357500834257693235785481673540211679099484063413761900568937199302648649792345591397075580537802181532368697360023812 (-79974045281565622803/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_2_3 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 3626586041881233045431019772111553384612174777021376699896290549075077669834701159149658936399176463200793074358663332505145826858323270013257227614967595796424397812174718819668294131320682650272756298002251821871660806296746469005382217818992770 (-2088491450306729721/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p77_2 : ChartTree 16 6 :=
  .split 1 false
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv330B0Span2p77_2_0)
        (.leaf leaf_adv330B0Span2p77_2_1))
      (.leaf leaf_adv330B0Span2p77_2_2))
    (.leaf leaf_adv330B0Span2p77_2_3)

private theorem support_adv330B0Span2p77_2 : ∀ j, ((model_adv330B0Span2p77_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p77_2_0_valid : leaf_adv330B0Span2p77_2_0.Valid model_adv330B0Span2p77_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p77_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_2_1_valid : leaf_adv330B0Span2p77_2_1.Valid model_adv330B0Span2p77_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p77_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_2_2_valid : leaf_adv330B0Span2p77_2_2.Valid model_adv330B0Span2p77_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p77_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_2_3_valid : leaf_adv330B0Span2p77_2_3.Valid model_adv330B0Span2p77_2 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv330B0Span2p77_2_3 (by decide +kernel)

private theorem valid_adv330B0Span2p77_2 : tree_adv330B0Span2p77_2.Valid model_adv330B0Span2p77_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p77_2_0_valid,leaf_adv330B0Span2p77_2_1_valid⟩,leaf_adv330B0Span2p77_2_2_valid⟩,leaf_adv330B0Span2p77_2_3_valid⟩

theorem middlePrimal_replay_adv330B0Span2p77_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p77_2.orders model_adv330B0Span2p77_2.signs := by
    simpa only [model_adv330B0Span2p77_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p77_2.orders model_adv330B0Span2p77_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p77_2.orders model_adv330B0Span2p77_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p77_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p77_0_0_valid
    · exact cap_adv330B0Span2p77_0_6_valid
    · exact cap_adv330B0Span2p77_0_2_valid
    · exact cap_adv330B0Span2p77_0_4_valid
    · exact cap_adv330B0Span2p77_0_3_valid
    · exact cap_adv330B0Span2p77_0_8_valid
  have hExtra : model_adv330B0Span2p77_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p77_2.extra.bound := by
    simp only [model_adv330B0Span2p77_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p77_2.signs i (model_adv330B0Span2p77_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p77_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p77_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p77_2 valid_adv330B0Span2p77_2
private def model_adv330B0Span2p77_3 : ChartReplay 64 27 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 264105549892313347723944656734760497656685736515602849312720881971009615194699964021813797856260131459975939788198477480977252963994735697760067259078770375537625874012705664758710837418409613997124273282695696246906865630790927056804054561436201481788916710063627276894679025454107497985329925433476676537083128505008824418086558831882925979922806873223710368814201996518392410624089648533794121616486406962972598217360843085023382923027614750944300887017312687824986219891143234706072567263424691581615547482996112031007617527814898566120442793401447922078586226433736498897099999241892386895030779034518224182251468996599758221548733299598929130923732688304859784248667319140488303348538272878153 j.val
  caps := ![cap_adv330B0Span2p77_0_0,cap_adv330B0Span2p77_0_2,cap_adv330B0Span2p77_0_4,cap_adv330B0Span2p77_0_1,cap_adv330B0Span2p77_0_5,cap_adv330B0Span2p77_0_3,cap_adv330B0Span2p77_0_6,cap_adv330B0Span2p77_0_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p77_3_0 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 451809551470319867277018065481508692862603688806832536795156587340452927541729117150918607807491401652756640681580649627997586253945050285607636552632327943225737365222566981013256765316217161663222826017108173685833139053673623616813925058904320 (-514254229760412982281/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_3_1 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 1077707076050127285879994693600945757208926791758467737341844406221024822977805361805194577450225214741331998468232796155514073815982060666080232519040612945102067278090436117853139130724113689360838697740319028374418052324175246276658717330989186 (-1040459693277496132089/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_3_2 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 1988464599567180643951474884466618092119353906972857344675684016085638434672397070765939637580252276139210907880112780146673612953513105514292116078227901676108719422235741879125659059093694011003669363203909900258581914239629598729403347252318338 (-2054990413264937562039/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_3_3 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 1782074237273898590577035872128597477553064692200812045907308621523847888920806047369159625496805706508798147557229211767112443906588286244976266740624390255280779098397668208614823223699905369760168683465555915404345187976013237989020023054827781 (-524012471928303300177/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_3_4 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 2720067343882843774346462586327222582885232009425327847412048611873495178519497548842365894150590778753080949589949864497665148512201511204189754780195993472277668116808285778236643524644884712711584691646313713040845767833156172435385925116833922 (-2073044087489881010319/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p77_3_5 : ReplayLeaf 27 8 := (decodeReplayLeaf 16 2503883283297407049866607384306757413741238721492766977948468353133563728475334655949920826924403863958964238248307420517180996532084158353846932769849828949541545689605350587298726338185698745038026661095703967952348427999252062088953029621833858 (-2095735906261330610379/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p77_3 : ChartTree 27 8 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p77_3_0)
          (.leaf leaf_adv330B0Span2p77_3_1))
        (.leaf leaf_adv330B0Span2p77_3_2))
      (.leaf leaf_adv330B0Span2p77_3_3))
    (.split 1 true
      (.leaf leaf_adv330B0Span2p77_3_4)
      (.leaf leaf_adv330B0Span2p77_3_5))

private theorem support_adv330B0Span2p77_3 : ∀ j, ((model_adv330B0Span2p77_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p77_3_0_valid : leaf_adv330B0Span2p77_3_0.Valid model_adv330B0Span2p77_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p77_3_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_3_1_valid : leaf_adv330B0Span2p77_3_1.Valid model_adv330B0Span2p77_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p77_3_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_3_2_valid : leaf_adv330B0Span2p77_3_2.Valid model_adv330B0Span2p77_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p77_3_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_3_3_valid : leaf_adv330B0Span2p77_3_3.Valid model_adv330B0Span2p77_3 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p77_3_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_3_4_valid : leaf_adv330B0Span2p77_3_4.Valid model_adv330B0Span2p77_3 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p77_3_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p77_3_5_valid : leaf_adv330B0Span2p77_3_5.Valid model_adv330B0Span2p77_3 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p77_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_adv330B0Span2p77_3_5 (by decide +kernel)

private theorem valid_adv330B0Span2p77_3 : tree_adv330B0Span2p77_3.Valid model_adv330B0Span2p77_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p77_3_0_valid,leaf_adv330B0Span2p77_3_1_valid⟩,leaf_adv330B0Span2p77_3_2_valid⟩,leaf_adv330B0Span2p77_3_3_valid⟩,⟨leaf_adv330B0Span2p77_3_4_valid,leaf_adv330B0Span2p77_3_5_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p77_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p77_3.orders model_adv330B0Span2p77_3.signs := by
    simpa only [model_adv330B0Span2p77_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p77_3.orders model_adv330B0Span2p77_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p77_3.orders model_adv330B0Span2p77_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p77_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p77_0_0_valid
    · exact cap_adv330B0Span2p77_0_2_valid
    · exact cap_adv330B0Span2p77_0_4_valid
    · exact cap_adv330B0Span2p77_0_1_valid
    · exact cap_adv330B0Span2p77_0_5_valid
    · exact cap_adv330B0Span2p77_0_3_valid
    · exact cap_adv330B0Span2p77_0_6_valid
    · exact cap_adv330B0Span2p77_0_7_valid
  have hExtra : model_adv330B0Span2p77_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p77_3.extra.bound := by
    simp only [model_adv330B0Span2p77_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p77_3.signs i (model_adv330B0Span2p77_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p77_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p77_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p77_3 valid_adv330B0Span2p77_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p77_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p77_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p77_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p77_3 p ha hb X h

#print axioms solution
