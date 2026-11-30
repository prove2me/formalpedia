-- Prove2me | solution 1 for Hlawka330.advB0Span2p1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:20:08.489442+00:00
-- url     : https://prove2.me/submissions/ba725526-f141-4761-9e0d-d659dbfce918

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
private def cap_adv330B0Span2p1_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p1_0_0_valid : cap_adv330B0Span2p1_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p1_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p1_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p1_0_1_valid : cap_adv330B0Span2p1_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p1_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p1_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p1_0_2_valid : cap_adv330B0Span2p1_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p1_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p1_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p1_0_3_valid : cap_adv330B0Span2p1_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p1_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p1_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p1_0_4_valid : cap_adv330B0Span2p1_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p1_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p1_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p1_0_5_valid : cap_adv330B0Span2p1_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p1_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p1_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p1_0_6_valid : cap_adv330B0Span2p1_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p1_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p1_0 : ChartReplay 64 98 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 52452327552480487831042095995485091015053924684307642653978192423139375067718721113134138699929199595676803448076708041417044883120324599079668949670060557188109260675756513450007140237241410130763652564263611409058461971126981820671435781589319847067625020076745999621408479459359900567269671899385391656906120963737829355032614412431403891227681404541145099151723519640308511531972407025567692098569994322050111964091555985630093125821454736092134232506741484840326142096255846139895550522700048467620261039866251862257508314853966412541295510662410235889840042003006733634319724286187029861426228584891684424530377488974904782881237536796604796500435057656455206642247450076462001696919793929441656004628152178931712920941337388497075485447716513615757570530437404436505622567124760468076860879783773031486022448956696002759501276832278816971270598924674535016236721663540823500008318096687338844831427994103915029673960836844876870750510667880226554823646344126135374602274093023232209304451750099913667965907983628853448190404825432561308818465618757960815957036905370780378267930297352742655000535742099293736087898601968821473058292494637587141624799676289348557060257956912311682800027481199265992786512529001469473444001127537967332714714849967987073763222305992189936597186530188560439180967383815438695888968167057615379937464603321364718674666255512059045911690315787760917076234516130274532394574813437279515393624871101807994792832447423209534955690607537889145640947262450144052822409752837919243260893336687475271879168443130783816755989143391251455841123524709444874840030364897664784176721782601118359327210201937481118106535508013316477234277573367599513795802267748115542140402817305122330097644898375144712876472395740818490062710838110850948396514564635267792860306535398968761031900870526093796972129364462233234133808875383306938375401171925633676590682757759154797014628087632246086434584889336987856435771247258783811999264274618019256335327160817215412236834972539380786384204867938341810439495644637673303613448419397581860878931388049528188382497837816148776836571752875620411217229450649744902366802131191275207936845362246053680476203912807972408858768497173352057205460298228531191819994608065364176216434341736600987544456865398550693348264405982545846779529237607066585344412160787156869358576039016154790088323843627597681181528844808185118613149724305296667821691295699112432870951571149642822820104776296198561864730720182804436625510799511502312533559770463554515269053132855696629207171296455984814 j.val
  caps := ![cap_adv330B0Span2p1_0_0,cap_adv330B0Span2p1_0_1,cap_adv330B0Span2p1_0_2,cap_adv330B0Span2p1_0_3,cap_adv330B0Span2p1_0_4,cap_adv330B0Span2p1_0_5,cap_adv330B0Span2p1_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p1_0_0 : ReplayLeaf 98 7 := (decodeReplayLeaf 12 5676095427642602389456632742897907317167339775232896869444177808290194639757807231820722857179281627543616538993700378263472820212180985166471988808018811207302670225054033090812477696 (-2084875306883683587051/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_1 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 502554000853271145824649423753841500262473613627060503424090658648739358238997470568226351367097489479091532878651820008790709735235949037871023662394067536784300778382625246957193333108429133247996292090218860393831504093702325184901616500900096 (-40929008937907547901/10000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_2 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 321022282882010179043472688770262742504719442882442197109737150446424819727324187147814358484487803506959924286882916747579819666313028448496791353569115035523568278544155861295726260622523749951355110541109482836980408739047556612597128932286723 (-1045600515274460110581/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_3 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 1176550674512166990465743498569331132967472136810138904810749584614369523565848653756545174350895710521822767762309135990355231348542212484702529596707619551223328224333870118390627792007260942379822498367148194772577053884286839523673387229675779 (-5075685513068781567/1250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_4 : ReplayLeaf 98 7 := (decodeReplayLeaf 15 132349770827217221188550199117536395347856242953098636600024783239984304030027104568033193365106701092920481689398461179403188213013357909712115545062742963679640880410949370897452673085593512732242824907960058576987919227306541315 (-2081739540973516740267/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_5 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 864925421922929741202530422309418600760933443504468010449238990773552023838330322786846042158555179211654395244656922338093841509479127958106872795420831516145102505048970465041069407825660863224254670547091931528331852509879120289054419320996099 (-1008258485357041854249/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_6 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 592396483098069726299809696922484369379984270557286161003549698345779615955210269301880993319291861476238328799484856497422949652382192179792997674916242910781409236503469287333176294080992855108671981562047129627165317840481022466002347140771969 (-2048628159616023269871/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_7 : ReplayLeaf 98 7 := (decodeReplayLeaf 13 26103864342636608531457802066797497591774479098587097441231244201492086237365291489911037121740690724365691281619975594929615854029462769550553158250873548668670312321164604775794383308635482426056833 (-494357194635692271201/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_8 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 2872958246814345814429940837649186902014146042367776324185939927518314854143531529523408604549913711082117994169664520372027650164926828476659121830968866545408840541213494799817117992666671747443130910753562359205738683368796843052696040445739269 (-2087370982860844971/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_9 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 2334071486287599125528451124406051444721864455233946459412765944835505963745653712408684356569337138185542875958509069608495298912672596387994977241806345239021190048785924313859134816027651145130636098669821810265023720803452363508417632711901445 (-1022395620530253339/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_10 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 1516666008549275657633717247708455860059607514473238743170220144824045733639893891390437737978454915409328941030888455595443979116173665333356750500330501767509391841035157476270727478584076326156407738595501431388030714918342822681330179355066629 (-102415563806015129247/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_11 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 1819306111690207051600711329025210091336098705914124625550501293986552178040596676648938557208245139669507617635393522162174373338760124398928275579216468886312319164216740173133860181318880961475394649090123810399982596166429607582093242701873413 (-41567254899104901/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_12 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 1528407939167743325995561246980606923807266322902475397945054918353226425689406084145291080773089661821373570007941236236996899140788567530396275261381284623976740859254622664516785550972310320721746363320618181623173595838962172424995122052235525 (-410821407776513769/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_13 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 359117795402033235369407244808419929075381201386135101856763808071910111844010541100858786741486990870583698778293992921417269133575064643050009361118702918632828247292379933174673339427074244046171635643778690131606774429747614431410936332570880 (-2091540415548661327287/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_14 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 964731819156442056352103394153375639581931694417323627224885296906040657873559878060348966336917485192584378739761408497199374735260361588817782427937742200835134267289219011257000411026986572457299314416579658894012905696399460840222560946151552 (-101512192879871847561/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_15 : ReplayLeaf 98 7 := (decodeReplayLeaf 15 255327033923540373150277252884116359469742917186972374336483486409536948167068805999476390050564422462214419655314427523769892441834049005522496495335574130724573566041838869649434434615224887690979493933187553992912530847637602560 (-2081747866623878356083/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_16 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 944690059901166426397653381312170906479385045835382263134961001358719786404530862092194014536298413834131621571221266740850607262173465690357671585934925763408152455007899871678653460425089942287564699054997134476224579305590768060701538867830914 (-126079548515949344949/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_17 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 2460613131108155080264447809428569985271431589122113114432324767399051191295490733633325238816299615814883798740060710738227252194996033406815381973424790810264569199248305126573417064694089407561246246112404838538343290018310139695218277379899648 (-2091289559068481967/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_18 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 2370820268267631746412833605761761252615529928597024099662077205277340835124985168116039266880829738854020677538853159480914208494167165771050925433605238888144360265922151036045942920097039430325982904453940186893946402091122231698544799017763072 (-255676285000908009/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_19 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 1763990582131928165173611035437097733508179040681484011314027650107191320802387211510428575530583839987180223424719325604153912881361592138092128594663583286098266522586330714001372876378429847593764850629922327350028573086135648549542636191203458 (-41003890061423301/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_20 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 1689084895014613684060456226571042972721228314963640916213223904720120165967231552140681862731132529768816305385708099106695520895721913850434857608753101316873603142276067705110855774897194212230119790077053433927238588250041784301136510072291590 (-2078185010679658017/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_21 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 1339501813984619831065234599452092222520414883591140941827072997219247995512007086165263683622899068807608170421617949350587311467957545122689435822148344482337466413513948435707168170941414877145968210342909004029150557948298542146317181613113472 (-1028079432274582811577/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_22 : ReplayLeaf 98 7 := (decodeReplayLeaf 14 61906906745631426872096234479842182219533833465897163358381469136626256639137742331074514916232677247586872000693855428721919001168167291722722168597448733133758548725390747986415322489668097937847425078278497648770 (-2057525664966575974797/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_23 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 776060481012763612850440784477047789914051749254453005498292444151350704951849934635592625512611666564236879198365083844360196296851439485581759569752510586606767706561085034439388896248735338946522036960768098718164444920973016238857757886148736 (-260928297738823456419/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_24 : ReplayLeaf 98 7 := (decodeReplayLeaf 16 1080316796245726967816606010062483530669984807566281935400978497495262314602267292951089947284431450658856904043663100891082494642023019307863729783918837901653878978235022505626867423672805282067056431605634185355820583809884210589896021119873285 (-104356440468776961177/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_0_25 : ReplayLeaf 98 7 := (decodeReplayLeaf 14 51663571594575954955100013768005676134286864162754655216514005253507387879954855569545278845067433087319644355706567716589036050576792900847949483180876134869434022140708707072820638737185431900848745732840492269829 (-2062958971736941703511/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p1_0 : ChartTree 98 7 :=
  .split 1 false
    (.split 0 true
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B0Span2p1_0_0)
          (.leaf leaf_adv330B0Span2p1_0_1))
        (.split 1 true
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv330B0Span2p1_0_2)
              (.leaf leaf_adv330B0Span2p1_0_3))
            (.leaf leaf_adv330B0Span2p1_0_4))
          (.leaf leaf_adv330B0Span2p1_0_5)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B0Span2p1_0_6)
          (.leaf leaf_adv330B0Span2p1_0_7))
        (.split 2 false
          (.split 1 true
            (.split 2 true
              (.leaf leaf_adv330B0Span2p1_0_8)
              (.leaf leaf_adv330B0Span2p1_0_9))
            (.leaf leaf_adv330B0Span2p1_0_10))
          (.split 2 true
            (.leaf leaf_adv330B0Span2p1_0_11)
            (.leaf leaf_adv330B0Span2p1_0_12)))))
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv330B0Span2p1_0_13)
              (.leaf leaf_adv330B0Span2p1_0_14))
            (.leaf leaf_adv330B0Span2p1_0_15))
          (.leaf leaf_adv330B0Span2p1_0_16))
        (.split 2 false
          (.split 0 true
            (.split 2 true
              (.leaf leaf_adv330B0Span2p1_0_17)
              (.leaf leaf_adv330B0Span2p1_0_18))
            (.leaf leaf_adv330B0Span2p1_0_19))
          (.split 2 true
            (.leaf leaf_adv330B0Span2p1_0_20)
            (.leaf leaf_adv330B0Span2p1_0_21))))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv330B0Span2p1_0_22)
          (.leaf leaf_adv330B0Span2p1_0_23))
        (.split 1 true
          (.leaf leaf_adv330B0Span2p1_0_24)
          (.leaf leaf_adv330B0Span2p1_0_25))))

private theorem support_adv330B0Span2p1_0 : ∀ j, ((model_adv330B0Span2p1_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p1_0_0_valid : leaf_adv330B0Span2p1_0_0.Valid model_adv330B0Span2p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p1_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_1_valid : leaf_adv330B0Span2p1_0_1.Valid model_adv330B0Span2p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p1_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_2_valid : leaf_adv330B0Span2p1_0_2.Valid model_adv330B0Span2p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 2 true false) leaf_adv330B0Span2p1_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_3_valid : leaf_adv330B0Span2p1_0_3.Valid model_adv330B0Span2p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 2 true true) leaf_adv330B0Span2p1_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_4_valid : leaf_adv330B0Span2p1_0_4.Valid model_adv330B0Span2p1_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_adv330B0Span2p1_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_5_valid : leaf_adv330B0Span2p1_0_5.Valid model_adv330B0Span2p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true) leaf_adv330B0Span2p1_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_6_valid : leaf_adv330B0Span2p1_0_6.Valid model_adv330B0Span2p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p1_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_7_valid : leaf_adv330B0Span2p1_0_7.Valid model_adv330B0Span2p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p1_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_8_valid : leaf_adv330B0Span2p1_0_8.Valid model_adv330B0Span2p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv330B0Span2p1_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_9_valid : leaf_adv330B0Span2p1_0_9.Valid model_adv330B0Span2p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p1_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_10_valid : leaf_adv330B0Span2p1_0_10.Valid model_adv330B0Span2p1_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p1_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_11_valid : leaf_adv330B0Span2p1_0_11.Valid model_adv330B0Span2p1_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p1_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_12_valid : leaf_adv330B0Span2p1_0_12.Valid model_adv330B0Span2p1_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_adv330B0Span2p1_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_13_valid : leaf_adv330B0Span2p1_0_13.Valid model_adv330B0Span2p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true false) leaf_adv330B0Span2p1_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_14_valid : leaf_adv330B0Span2p1_0_14.Valid model_adv330B0Span2p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_adv330B0Span2p1_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_15_valid : leaf_adv330B0Span2p1_0_15.Valid model_adv330B0Span2p1_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_adv330B0Span2p1_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_16_valid : leaf_adv330B0Span2p1_0_16.Valid model_adv330B0Span2p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p1_0_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_17_valid : leaf_adv330B0Span2p1_0_17.Valid model_adv330B0Span2p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_adv330B0Span2p1_0_17 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_18_valid : leaf_adv330B0Span2p1_0_18.Valid model_adv330B0Span2p1_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_adv330B0Span2p1_0_18 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_19_valid : leaf_adv330B0Span2p1_0_19.Valid model_adv330B0Span2p1_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_adv330B0Span2p1_0_19 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_20_valid : leaf_adv330B0Span2p1_0_20.Valid model_adv330B0Span2p1_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p1_0_20 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_21_valid : leaf_adv330B0Span2p1_0_21.Valid model_adv330B0Span2p1_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true) leaf_adv330B0Span2p1_0_21 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_22_valid : leaf_adv330B0Span2p1_0_22.Valid model_adv330B0Span2p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_adv330B0Span2p1_0_22 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_23_valid : leaf_adv330B0Span2p1_0_23.Valid model_adv330B0Span2p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p1_0_23 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_24_valid : leaf_adv330B0Span2p1_0_24.Valid model_adv330B0Span2p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv330B0Span2p1_0_24 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_0_25_valid : leaf_adv330B0Span2p1_0_25.Valid model_adv330B0Span2p1_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv330B0Span2p1_0_25 (by decide +kernel)

private theorem valid_adv330B0Span2p1_0 : tree_adv330B0Span2p1_0.Valid model_adv330B0Span2p1_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p1_0_0_valid,leaf_adv330B0Span2p1_0_1_valid⟩,⟨⟨⟨leaf_adv330B0Span2p1_0_2_valid,leaf_adv330B0Span2p1_0_3_valid⟩,leaf_adv330B0Span2p1_0_4_valid⟩,leaf_adv330B0Span2p1_0_5_valid⟩⟩,⟨⟨leaf_adv330B0Span2p1_0_6_valid,leaf_adv330B0Span2p1_0_7_valid⟩,⟨⟨⟨leaf_adv330B0Span2p1_0_8_valid,leaf_adv330B0Span2p1_0_9_valid⟩,leaf_adv330B0Span2p1_0_10_valid⟩,⟨leaf_adv330B0Span2p1_0_11_valid,leaf_adv330B0Span2p1_0_12_valid⟩⟩⟩⟩,⟨⟨⟨⟨⟨leaf_adv330B0Span2p1_0_13_valid,leaf_adv330B0Span2p1_0_14_valid⟩,leaf_adv330B0Span2p1_0_15_valid⟩,leaf_adv330B0Span2p1_0_16_valid⟩,⟨⟨⟨leaf_adv330B0Span2p1_0_17_valid,leaf_adv330B0Span2p1_0_18_valid⟩,leaf_adv330B0Span2p1_0_19_valid⟩,⟨leaf_adv330B0Span2p1_0_20_valid,leaf_adv330B0Span2p1_0_21_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p1_0_22_valid,leaf_adv330B0Span2p1_0_23_valid⟩,⟨leaf_adv330B0Span2p1_0_24_valid,leaf_adv330B0Span2p1_0_25_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p1_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p1_0.orders model_adv330B0Span2p1_0.signs := by
    simpa only [model_adv330B0Span2p1_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p1_0.orders model_adv330B0Span2p1_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p1_0.orders model_adv330B0Span2p1_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p1_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p1_0_0_valid
    · exact cap_adv330B0Span2p1_0_1_valid
    · exact cap_adv330B0Span2p1_0_2_valid
    · exact cap_adv330B0Span2p1_0_3_valid
    · exact cap_adv330B0Span2p1_0_4_valid
    · exact cap_adv330B0Span2p1_0_5_valid
    · exact cap_adv330B0Span2p1_0_6_valid
  have hExtra : model_adv330B0Span2p1_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p1_0.extra.bound := by
    simp only [model_adv330B0Span2p1_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p1_0.signs i (model_adv330B0Span2p1_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p1_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p1_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p1_0 valid_adv330B0Span2p1_0
private def model_adv330B0Span2p1_1 : ChartReplay 64 68 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 134834080582880638674854193723199347399211455291039414159629931205566627037198044250217152547376818365420735355807630385958268040324760797769639120834892714504403826921744824567689134755130452456495912864020449628959335706666021967000993504543176052325315349870909624415545758367044840161891568647745073418052558271902868255033554893705053992284132347490475929281709873430204142574176522611446047565005675708154283043189554861325197180994021484954289132062982162260827152079992876606289817970375178070634082138650234114230267846943759647347511423126644666211232566937751509399079834651732481462184056424452373964615536645226613308717391684259785875156043063717347539424151495866549952849215660332097152332177925703120382328180023969354090621511725450736403316500010867634559347962110435698983370357866891398257804081975543580700548116552798686243051388257966480321028803836391436063708057314647607127498248832920027262171080408352842326838391296535741886255386212767974893016670878262347633644190291634154677954130748888624441669168527332380848767900084292715536116277181705005480948363735530898293698192507272274623382641239179792565146446579962096779813574117424918390603022037523187205351958309814928955226662103091767022515857838121260782162240227988093879270703848210726260851692955756014446185282425044014113840959898125695531787780621545754851749334470593373015909807976256419783883381011957075306200176238118585090026435740742495610930873512411876456756419469347895231848761801556535537167823755026287181229702793507418744860186521797671280543248763401945365244709731199443443007775813711761420409339071082401589863247911900102838354824827763800911929662069849640097321102511924503878208938047356645142694920271552901372065424741050704205174051007675683 j.val
  caps := ![cap_adv330B0Span2p1_0_0,cap_adv330B0Span2p1_0_2,cap_adv330B0Span2p1_0_3,cap_adv330B0Span2p1_0_6,cap_adv330B0Span2p1_0_4,cap_adv330B0Span2p1_0_5,cap_adv330B0Span2p1_0_1]
  extra := asRow 0 0

private def leaf_adv330B0Span2p1_1_0 : ReplayLeaf 68 7 := (decodeReplayLeaf 12 2904948751262063378232879137923086681378685736070748754047146759872151224736948201295975355642678661451348161459289476837860499247015550897639050193221264952814930576454766866735464704 (-1033687615877911162749/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_1 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 1290086930213881340991045220470071568032486263535045993251540489118001525672817906078587011422342466033056487355604764707638691573992132809061523478735436758326731193238001902814302039074546756973792615174133696197510200964490895281479215889940736 (-1019280154100268284799/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_2 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 284524775648985189275790330836021497601244871021426811179298631835179531271334116722187860624643369829388559185579659860399129723518008723918295925420855935502628059281006077016814546390076676269911244471349015254252474602419204646800786896273666 (-2094423987937993792503/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_3 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 691195827823697395906452717732739378339792289978956373427020148325681903231171896475570173087006372040681693375871061379369949953259084769400322257979469766599951368825859379543427506806167312466052134491589620165693285810397074068825835120521346 (-258299805378170381913/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_4 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 331479735126481514255337846879874812267920795346677774112607275169802494706647638207596133764686329566919041201275305663624013506400669211169483836060907958502302060276648172304292801649490701750259506412994009557052464815432216920343074352300290 (-201692296051436154609/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_5 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 1089178092535327952565739274324717551307430941898670659680463745531490810544172747653905701355534034636380110473084566848910832977642680638602930257414281572278261984238671063705045481695589112382619885269190821929762696664664889352709179551838337 (-407935380948341841/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_6 : ReplayLeaf 68 7 := (decodeReplayLeaf 15 29979461962810960637999763076982508967183007646570231226347246581800571256962153045286516651526341049996475816233276504925053241250697813499627174658584518217302041512542468385085784374569708774591967904505842393386004749807849601 (-494311086124838137341/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_7 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 2628355968264710251457102723498876667987654383747736521362297625779045439203768114792029710634521987609896750299513311406908932999627808614394241939815173712967453495243669098221285112712384502117301712308118532011983826695467964444363417482068229 (-523923438805639986573/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_8 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 1114704684365617830131994843056869736818163768905613935754469619091374739504010582169769138673142408074278974851652184315596376448775043348386116232890958918878074193782204887041668934311494533783341318697849236162107390172966271374010630094881029 (-1026429093246714368667/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_9 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 373226350205546348219454995845502902887486014394463348619512736210871480416731387200172958023486376988879490967358958245809094456408398536334784659208021768049558655338160169304236482062667481041724109086392766988467086925166761859114545529508096 (-523596097985644026093/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_10 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 1143505349423246249347584699402426959994161157175751721072746301920154969537171676321860747038167121464681357326915856992175758280212166321993902371407755821335057436304208310512262217828731926449683816454449925494828783608770816484433528367513856 (-411976566773556111/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_11 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 371532830821183011281764773965601745803492717427768167449467147027407490092509869051523996638595569083344021898027017298894182830124554276517063615612085733681541864168425381631994992641256141224581253077282544615947202523620312420755336863268994 (-1008488426187540764973/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_12 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 2318155691197325331609951532941542207914079381130463238242772008279578378208689577268207902891352133715420968652970985447442781716503188296749367195308546568318168292255429502579936361862932380419954296306689002079608054193638197918188985139757312 (-2094303176087531583/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_13 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 1108956621502093066140580190163214255856051370850443013334027975171447980127543104419216996527591580497991661721639566255157622287576895373750367475188838720739914788740870344029078969379856460317071147180869783305895539995658251774381828072337538 (-2053244689104786391683/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_14 : ReplayLeaf 68 7 := (decodeReplayLeaf 11 1683504019542031390752104074702106190021597061132752312526625185192011306728507209247369250146417627505138838233641427786164283824245262746492181573487812750819434070274 (-506235035192410063773/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_15 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 1054655515733279165993505125183683983272229943242680718185587915060689772195372473420539498253596348031635377756740960752293676919481013979380976833546164006870604095196273109414768340747121525535160492311612740716014973249466266870718583779000578 (-2090663007716530865997/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_16 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 992455417554640265889415094852782877179393429588575668491443543106437738391592959756224274117082194064388890047424135279619020462912545866461649865094502709807096312272778759127161578122362598075014336022053697941923911885287819925738256925413637 (-209556478003718554083/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p1_1_17 : ReplayLeaf 68 7 := (decodeReplayLeaf 14 353859753965862530869906937408891391989246825928976372543132225713667001649119505219929769780113235129670875937096300934309133689728207011239661231203338330257686498961302218261281952647408980967938956876386042117 (-515165488448793804009/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p1_1 : ChartTree 68 7 :=
  .split 1 false
    (.split 0 true
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B0Span2p1_1_0)
          (.leaf leaf_adv330B0Span2p1_1_1))
        (.split 1 true
          (.split 2 false
            (.leaf leaf_adv330B0Span2p1_1_2)
            (.leaf leaf_adv330B0Span2p1_1_3))
          (.leaf leaf_adv330B0Span2p1_1_4)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B0Span2p1_1_5)
          (.leaf leaf_adv330B0Span2p1_1_6))
        (.split 1 true
          (.leaf leaf_adv330B0Span2p1_1_7)
          (.leaf leaf_adv330B0Span2p1_1_8))))
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.leaf leaf_adv330B0Span2p1_1_9)
            (.leaf leaf_adv330B0Span2p1_1_10))
          (.leaf leaf_adv330B0Span2p1_1_11))
        (.split 0 true
          (.leaf leaf_adv330B0Span2p1_1_12)
          (.leaf leaf_adv330B0Span2p1_1_13)))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv330B0Span2p1_1_14)
          (.leaf leaf_adv330B0Span2p1_1_15))
        (.split 1 true
          (.leaf leaf_adv330B0Span2p1_1_16)
          (.leaf leaf_adv330B0Span2p1_1_17))))

private theorem support_adv330B0Span2p1_1 : ∀ j, ((model_adv330B0Span2p1_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p1_1_0_valid : leaf_adv330B0Span2p1_1_0.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p1_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_1_valid : leaf_adv330B0Span2p1_1_1.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p1_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_2_valid : leaf_adv330B0Span2p1_1_2.Valid model_adv330B0Span2p1_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_adv330B0Span2p1_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_3_valid : leaf_adv330B0Span2p1_1_3.Valid model_adv330B0Span2p1_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_adv330B0Span2p1_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_4_valid : leaf_adv330B0Span2p1_1_4.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 1 true true) leaf_adv330B0Span2p1_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_5_valid : leaf_adv330B0Span2p1_1_5.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p1_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_6_valid : leaf_adv330B0Span2p1_1_6.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p1_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_7_valid : leaf_adv330B0Span2p1_1_7.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true false) leaf_adv330B0Span2p1_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_8_valid : leaf_adv330B0Span2p1_1_8.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_adv330B0Span2p1_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_9_valid : leaf_adv330B0Span2p1_1_9.Valid model_adv330B0Span2p1_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_adv330B0Span2p1_1_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_10_valid : leaf_adv330B0Span2p1_1_10.Valid model_adv330B0Span2p1_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_adv330B0Span2p1_1_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_11_valid : leaf_adv330B0Span2p1_1_11.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p1_1_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_12_valid : leaf_adv330B0Span2p1_1_12.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_adv330B0Span2p1_1_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_13_valid : leaf_adv330B0Span2p1_1_13.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span2p1_1_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_14_valid : leaf_adv330B0Span2p1_1_14.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_adv330B0Span2p1_1_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_15_valid : leaf_adv330B0Span2p1_1_15.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p1_1_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_16_valid : leaf_adv330B0Span2p1_1_16.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv330B0Span2p1_1_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p1_1_17_valid : leaf_adv330B0Span2p1_1_17.Valid model_adv330B0Span2p1_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p1_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv330B0Span2p1_1_17 (by decide +kernel)

private theorem valid_adv330B0Span2p1_1 : tree_adv330B0Span2p1_1.Valid model_adv330B0Span2p1_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p1_1_0_valid,leaf_adv330B0Span2p1_1_1_valid⟩,⟨⟨leaf_adv330B0Span2p1_1_2_valid,leaf_adv330B0Span2p1_1_3_valid⟩,leaf_adv330B0Span2p1_1_4_valid⟩⟩,⟨⟨leaf_adv330B0Span2p1_1_5_valid,leaf_adv330B0Span2p1_1_6_valid⟩,⟨leaf_adv330B0Span2p1_1_7_valid,leaf_adv330B0Span2p1_1_8_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv330B0Span2p1_1_9_valid,leaf_adv330B0Span2p1_1_10_valid⟩,leaf_adv330B0Span2p1_1_11_valid⟩,⟨leaf_adv330B0Span2p1_1_12_valid,leaf_adv330B0Span2p1_1_13_valid⟩⟩,⟨⟨leaf_adv330B0Span2p1_1_14_valid,leaf_adv330B0Span2p1_1_15_valid⟩,⟨leaf_adv330B0Span2p1_1_16_valid,leaf_adv330B0Span2p1_1_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p1_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p1_1.orders model_adv330B0Span2p1_1.signs := by
    simpa only [model_adv330B0Span2p1_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p1_1.orders model_adv330B0Span2p1_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p1_1.orders model_adv330B0Span2p1_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p1_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p1_0_0_valid
    · exact cap_adv330B0Span2p1_0_2_valid
    · exact cap_adv330B0Span2p1_0_3_valid
    · exact cap_adv330B0Span2p1_0_6_valid
    · exact cap_adv330B0Span2p1_0_4_valid
    · exact cap_adv330B0Span2p1_0_5_valid
    · exact cap_adv330B0Span2p1_0_1_valid
  have hExtra : model_adv330B0Span2p1_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p1_1.extra.bound := by
    simp only [model_adv330B0Span2p1_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p1_1.signs i (model_adv330B0Span2p1_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p1_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p1_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p1_1 valid_adv330B0Span2p1_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p1_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p1_1 p ha hb X h

#print axioms solution
