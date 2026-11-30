-- Prove2me | solution 1 for Hlawka330.advB0Span2p104
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:49:21.718045+00:00
-- url     : https://prove2.me/submissions/c809ef21-4845-47d4-81ab-6dd72b96719b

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
private def cap_adv330B0Span2p104_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p104_0_0_valid : cap_adv330B0Span2p104_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p104_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p104_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p104_0_1_valid : cap_adv330B0Span2p104_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p104_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p104_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p104_0_2_valid : cap_adv330B0Span2p104_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p104_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p104_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p104_0_3_valid : cap_adv330B0Span2p104_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p104_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p104_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p104_0_4_valid : cap_adv330B0Span2p104_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p104_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p104_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p104_0_5_valid : cap_adv330B0Span2p104_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p104_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p104_0 : ChartReplay 64 32 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1379596197428159530816126584332591185703039033022549753198181707245438683583067049524155963497658567058949030342698036352131823737675613465257431441638363767069382192045975132863334231319658779767873970945679939130493697936291692864437645356451587979864896572151169718187856895777314244232037442456587382068270982391377072044277383214043970090600614888409700125633989647544042039779089129830359398406424209495018096446457540766313629557571533168008149726119586146905872773993569520998611495721237187858287359705265514235757544765340685078409959471650323196752020759315030421761665396830129161311432120225979983144741853252804601149283959812448713381784853669681117161951683904038533327047058497982736346279143213361538457193523686331536782669686013080218631957310855128257555277366626728777908850488966533197475266406329681897176 j.val
  caps := ![cap_adv330B0Span2p104_0_0,cap_adv330B0Span2p104_0_1,cap_adv330B0Span2p104_0_2,cap_adv330B0Span2p104_0_3,cap_adv330B0Span2p104_0_4,cap_adv330B0Span2p104_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p104_0_0 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2642967932110974014225954259436656551092025180038580743858069267248569977270023051739223103119895595787009113559934636084877797368570035940055063734804090762666259277444368810845957357298242845874041016297475888672626202133771065222107889548406913 (-2073058443331120580349/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_0_1 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2940038706431499582364861106659168546608488874779475023951907802434928698831354474007363054142961437111806147765213152661231257394160190446967469284829492755403094521032681920269042358186117147865425253762613387932998482854532745748669965577646209 (-104831676488249852421/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_0_2 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3504425490918530577570903283750753214900059670671732239893996773992949171722949581488554973819355178100267288199186318376859313713261195425638000544069960817597770098905309738994498292044031575546048989203688233829425965628182057691504955719594113 (-630669106785561/156250000000000:ℚ) true)
private def leaf_adv330B0Span2p104_0_3 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2269647032263105142299714186953053059817052052539857926255026273951642405090275330320667307089422197278921709673928733560915128389770658330680588581733536160959360196322614197108636475072103055812254852255890925786454552528876134098529332306354434 (-2083538789672956635543/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_0_4 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 3355485699101687047153032482841653472056596535574702522059845128014696768060703613879588912775819463842703061283650777751524896474535711807967084556192053619109216251385782715146886043022553166208736084933733574957618370919754080437592168456044673 (-1932369204694326021/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_0_5 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 1759976697912648277788246950604797590299420625397214316851824522410981304332210033334307247718631789690372470500348070094128698674953300954512332268223078452663800237627375454416058645640779898712636333573906847035965513726368618238093587531354373 (-52386329195838296643/12500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_0_6 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 1868587374702974301851689079628101386117003640664797776262210442703954906761764201743284287596881472960463812842012743631018008856943070044306602420221948169841126945109701287048332515746442600206535537062752616836102562777884050577578107718324353 (-64573950371776541031/15625000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_0_7 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 1751288769998302599189122270942867807633981261095239688150784783860379650738939476161078387449294980214306944515427427550417528717706813403336732853208677051058827238415407540307653953095658631091228930867596279349437035933029923770901425504190725 (-524304690395878929009/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_0_8 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2373570407470293482236528336239270726570424805132829604123209543887803639341415303808175920750286986279014364378242893812732355139549512829312380192172181824401278457183771402428563615057279610588539324268292722933803590762714436826443713988317322 (-1045758247434388615197/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_0_9 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2429211159013763191098001100136356861489744497718004653266560654643213996754410300526381099617113456948877004096295423032629545397399522026208586863015962827752784561317181078290360400205841285033426592212743050840142239488838829242219505217372296 (-1047493310588364873117/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_0_10 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2294834701422299366930185666703460922813659932917444084231389014333290629705355056721526861017229951232088493650662856880903046153077158102908267204718769292917314323745018301107486120040821286232783828141724713098569904892787671106296514734080773 (-2094385723817101704783/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p104_0 : ChartTree 32 6 :=
  .split 0 false
    (.split 1 false
      (.leaf leaf_adv330B0Span2p104_0_0)
      (.split 2 false
        (.leaf leaf_adv330B0Span2p104_0_1)
        (.leaf leaf_adv330B0Span2p104_0_2)))
    (.split 2 false
      (.split 0 true
        (.split 2 true
          (.leaf leaf_adv330B0Span2p104_0_3)
          (.leaf leaf_adv330B0Span2p104_0_4))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv330B0Span2p104_0_5)
            (.split 1 true
              (.leaf leaf_adv330B0Span2p104_0_6)
              (.leaf leaf_adv330B0Span2p104_0_7)))
          (.leaf leaf_adv330B0Span2p104_0_8)))
      (.split 2 true
        (.leaf leaf_adv330B0Span2p104_0_9)
        (.leaf leaf_adv330B0Span2p104_0_10)))

private theorem support_adv330B0Span2p104_0 : ∀ j, ((model_adv330B0Span2p104_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p104_0_0_valid : leaf_adv330B0Span2p104_0_0.Valid model_adv330B0Span2p104_0 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p104_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_0_1_valid : leaf_adv330B0Span2p104_0_1.Valid model_adv330B0Span2p104_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_adv330B0Span2p104_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_0_2_valid : leaf_adv330B0Span2p104_0_2.Valid model_adv330B0Span2p104_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_adv330B0Span2p104_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_0_3_valid : leaf_adv330B0Span2p104_0_3.Valid model_adv330B0Span2p104_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_adv330B0Span2p104_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_0_4_valid : leaf_adv330B0Span2p104_0_4.Valid model_adv330B0Span2p104_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_adv330B0Span2p104_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_0_5_valid : leaf_adv330B0Span2p104_0_5.Valid model_adv330B0Span2p104_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_adv330B0Span2p104_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_0_6_valid : leaf_adv330B0Span2p104_0_6.Valid model_adv330B0Span2p104_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p104_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_0_7_valid : leaf_adv330B0Span2p104_0_7.Valid model_adv330B0Span2p104_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_adv330B0Span2p104_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_0_8_valid : leaf_adv330B0Span2p104_0_8.Valid model_adv330B0Span2p104_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_adv330B0Span2p104_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_0_9_valid : leaf_adv330B0Span2p104_0_9.Valid model_adv330B0Span2p104_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p104_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_0_10_valid : leaf_adv330B0Span2p104_0_10.Valid model_adv330B0Span2p104_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_adv330B0Span2p104_0_10 (by decide +kernel)

private theorem valid_adv330B0Span2p104_0 : tree_adv330B0Span2p104_0.Valid model_adv330B0Span2p104_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p104_0_0_valid,⟨leaf_adv330B0Span2p104_0_1_valid,leaf_adv330B0Span2p104_0_2_valid⟩⟩,⟨⟨⟨leaf_adv330B0Span2p104_0_3_valid,leaf_adv330B0Span2p104_0_4_valid⟩,⟨⟨leaf_adv330B0Span2p104_0_5_valid,⟨leaf_adv330B0Span2p104_0_6_valid,leaf_adv330B0Span2p104_0_7_valid⟩⟩,leaf_adv330B0Span2p104_0_8_valid⟩⟩,⟨leaf_adv330B0Span2p104_0_9_valid,leaf_adv330B0Span2p104_0_10_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p104_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p104_0.orders model_adv330B0Span2p104_0.signs := by
    simpa only [model_adv330B0Span2p104_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p104_0.orders model_adv330B0Span2p104_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p104_0.orders model_adv330B0Span2p104_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p104_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p104_0_0_valid
    · exact cap_adv330B0Span2p104_0_1_valid
    · exact cap_adv330B0Span2p104_0_2_valid
    · exact cap_adv330B0Span2p104_0_3_valid
    · exact cap_adv330B0Span2p104_0_4_valid
    · exact cap_adv330B0Span2p104_0_5_valid
  have hExtra : model_adv330B0Span2p104_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p104_0.extra.bound := by
    simp only [model_adv330B0Span2p104_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p104_0.signs i (model_adv330B0Span2p104_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p104_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p104_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p104_0 valid_adv330B0Span2p104_0
private def cap_adv330B0Span2p104_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p104_1_4_valid : cap_adv330B0Span2p104_1_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p104_1_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p104_1 : ChartReplay 64 29 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3108244135479151405407707450614630090875749162292306576015259655576766238721159493766178575743660381452868902227614497266265866186429180500185615861230643600842185864439213634228864808786710795576869399608875904070794102608895079712931587687441841773570433661419978796041712131259056441949700343661916042601805560480330102705087765634641638563232107076092821418511151117378106622847777828890662838082690341948686837548967893257036675471703998319208044362059460096861162586256465654587417655934948922136461159388597204006784031618618485381173933162511385705685505931016930168680530939407652833362059490151724609870335664925657070661235090147895588253812923646340476938029166530663186078209050646532370420965493311449341502311378786644803144714835962059 j.val
  caps := ![cap_adv330B0Span2p104_0_0,cap_adv330B0Span2p104_0_1,cap_adv330B0Span2p104_0_2,cap_adv330B0Span2p104_0_5,cap_adv330B0Span2p104_1_4]
  extra := asRow 0 0

private def leaf_adv330B0Span2p104_1_0 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 2290818394838400640118652844013869819924880500008357354183156966240125291888719671947015888367504696124328077110143147533819233566570731537729836515183716734720199345522991728286970931006606097070206890244867989061769734387485262921250064484143233 (-414595518502806248619/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_1_1 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 2663549852629176189878252203907678812697457924226939190137164305547894830835265284867543323071778227122596448201822766802055227130950865412806266205977990378640858505737696601121389925665352248892851391884642721136481630352433870178127160856526977 (-2087441494143916356891/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_1_2 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 2431340990545645692592530972789354944425450360689179607928336310174279255031788310548470934821889714426793138175673429556868951197637321821957876139225292343531762999602198975110173638515789653970283933632519961322591973171546308744794550160466049 (-2061926591169751660017/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_1_3 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 1857746902332582965117310105049574984138626380327253191258556819596101013797279259143228446031680449205897263848672318204192444840426582736522396852469657590221118154750571650386464420778004495862020332996877752731944747899384035063925338148585731 (-2095798228718215248651/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_1_4 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 2613543937938528906729666358386889109947632090263757300287555289549594943995535925129532631551999049966174982999332508591294804378621820748212481899964667063091174278642060203320198342099437781767500637894502510194495158705323732617546512149581955 (-1033828091186553993501/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_1_5 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 1661325924883603706416605033058495295426779561154389413043553167329051005477689196112222578934358183826762623312894664324141322666703457333059869561643033944762017978607063494534315979707412435251428553316466257700243229981021583801836503137222915 (-2060626770310482221391/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_1_6 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 1703872857976201810297883073427439116564008020330437202353619412966383101176432599656748858760831273255877605661568647134979104698491726195527707145036926919182572692441503220521477932395381303770613798184172254834977553742192114002588321428312323 (-2088158932182421042881/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p104_1 : ChartTree 29 5 :=
  .split 0 false
    (.split 1 false
      (.leaf leaf_adv330B0Span2p104_1_0)
      (.leaf leaf_adv330B0Span2p104_1_1))
    (.split 1 false
      (.split 0 true
        (.leaf leaf_adv330B0Span2p104_1_2)
        (.leaf leaf_adv330B0Span2p104_1_3))
      (.split 0 true
        (.leaf leaf_adv330B0Span2p104_1_4)
        (.split 1 true
          (.leaf leaf_adv330B0Span2p104_1_5)
          (.leaf leaf_adv330B0Span2p104_1_6))))

private theorem support_adv330B0Span2p104_1 : ∀ j, ((model_adv330B0Span2p104_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p104_1_0_valid : leaf_adv330B0Span2p104_1_0.Valid model_adv330B0Span2p104_1 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p104_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_1_1_valid : leaf_adv330B0Span2p104_1_1.Valid model_adv330B0Span2p104_1 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p104_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_1_2_valid : leaf_adv330B0Span2p104_1_2.Valid model_adv330B0Span2p104_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv330B0Span2p104_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_1_3_valid : leaf_adv330B0Span2p104_1_3.Valid model_adv330B0Span2p104_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv330B0Span2p104_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_1_4_valid : leaf_adv330B0Span2p104_1_4.Valid model_adv330B0Span2p104_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv330B0Span2p104_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_1_5_valid : leaf_adv330B0Span2p104_1_5.Valid model_adv330B0Span2p104_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_adv330B0Span2p104_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_1_6_valid : leaf_adv330B0Span2p104_1_6.Valid model_adv330B0Span2p104_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_adv330B0Span2p104_1_6 (by decide +kernel)

private theorem valid_adv330B0Span2p104_1 : tree_adv330B0Span2p104_1.Valid model_adv330B0Span2p104_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p104_1_0_valid,leaf_adv330B0Span2p104_1_1_valid⟩,⟨⟨leaf_adv330B0Span2p104_1_2_valid,leaf_adv330B0Span2p104_1_3_valid⟩,⟨leaf_adv330B0Span2p104_1_4_valid,⟨leaf_adv330B0Span2p104_1_5_valid,leaf_adv330B0Span2p104_1_6_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p104_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p104_1.orders model_adv330B0Span2p104_1.signs := by
    simpa only [model_adv330B0Span2p104_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p104_1.orders model_adv330B0Span2p104_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p104_1.orders model_adv330B0Span2p104_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p104_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p104_0_0_valid
    · exact cap_adv330B0Span2p104_0_1_valid
    · exact cap_adv330B0Span2p104_0_2_valid
    · exact cap_adv330B0Span2p104_0_5_valid
    · exact cap_adv330B0Span2p104_1_4_valid
  have hExtra : model_adv330B0Span2p104_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p104_1.extra.bound := by
    simp only [model_adv330B0Span2p104_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p104_1.signs i (model_adv330B0Span2p104_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p104_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p104_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p104_1 valid_adv330B0Span2p104_1
private def cap_adv330B0Span2p104_2_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p104_2_0_valid : cap_adv330B0Span2p104_2_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p104_2_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p104_2_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p104_2_6_valid : cap_adv330B0Span2p104_2_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p104_2_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p104_2 : ChartReplay 64 48 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1689421610553751163491537464500007932094122780959155437667971038490863508898261369010194362054217385364826203903386729708668931742371319886269774384066134469332038960925736207470616046444493305481722212679818561122180857348337643446352437755015086522442526298413879415681015105382911341946309828370584653319987690794071440050454977976601808095467950854343850880841983129290102751299616164660103483891832665277768222287459153879717745757810801262200488041528663923863291159463106681382460573585122297797357482795283945391625291501991403712177788072172706059906713810349059070770151293617554299756642295975924220691759637746400663205350635288097516857481292110924788245719275344260850002009518539361131898984541296035687137596485625870728390681862950338685221580862035379686950816311313758667987540109161461302069175426769796740695534551763177518368067026297623411924588484200797991361101780582343834559006353865470043349352111248936331053986738344849097367558912357362339677955829782963992386208046511784371754493271922404981049874541057064300547578424853229203227442663738388732604601902073461976923573854416905157652810135699407132305252190367093401222211049906147415658258500331662727237176171510676096381418602622440365344703464456384146985 j.val
  caps := ![cap_adv330B0Span2p104_2_0,cap_adv330B0Span2p104_0_0,cap_adv330B0Span2p104_0_3,cap_adv330B0Span2p104_0_1,cap_adv330B0Span2p104_0_2,cap_adv330B0Span2p104_0_4,cap_adv330B0Span2p104_2_6,cap_adv330B0Span2p104_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p104_2_0 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1888208163453311478332288074981993959294184174303499576522751627633665121279788396385147468172411123373457744941566821215205700784214078962711510410469961322438958849257674829075829073334203663873842470222874984823345019116454005794715330175897856 (-2094532954053291087039/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_2_1 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 2562316031462262440531105011938588650360546555464019790825369247815014487373795342770556964424405942621688898783742152189481221369905360460062403027107556123069705538790529237321867525674664311445586697809470053935997747481945024485042727750746370 (-2070178713864075455439/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_2_2 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1681566760835404201196211463843978335336844024601986693818699529152481222639824195451922316820220159210079750320114778717810604909226972827082732809610159813563231208446267055571817652471099308462103841017282178911817063995322226470957097923727620 (-2095765822716680126169/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_2_3 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1477565162618838627531708985497271662280198465291306629477170624767606775398786637075619157000999652274481777130166857645278916604448948106174973995372349031436345537120594973492657187401581354191717333228173412047990583551660087342660297383460994 (-2071105992778789485003/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_2_4 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 2407058400157989977211128427301879638759222660353116917133885267917355432113599502479319280164678940658943766470167087867223885511814217313162722445478154702026333776415671256103079661975664411749520715575467503598156859296930397100820608347382022 (-2086356802785137187621/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_2_5 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1865666549958990617741282004375030004604397430695895796759039414420990954092224209080159126370672697524532060404000114811553784739115820584566117970036348584782477939511631327428778287890719265823139596037439118912398186639070892630750053533524097 (-2050840758185829893163/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_2_6 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1763347301067675059821955752730595563651681937759705765282809820620981306516473069174698137836468908964618311659611510607648446609140215645418480387875291509593472725766985215439133549244789508269060606092693505319369792425627709594038736254824711 (-262145706207980854623/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_2_7 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 2163259799676035963619286943137673540114153470692833878168382220835801387678272299628073301125039118094972110689394234054386126256860998561846523378978604687431755622651988618500802852585396717444971734401297182508322144334368761596545416786034818 (-515588901257391555879/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_2_8 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 1725905618619113275604521988802727220350408800684719243724470096043054443919115881747242466294905326839373066475114924088526027151118174999286562227582571672348822884970481054058571447972400393501262961606747549788632326366107196248473826649841794 (-52312769509374700089/12500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p104_2_9 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 2048855139282165324573027085845104906812837496462776292705285837415691046788688849119972673773313709238008872780899378000868716245638342015686769932700841790059529329667663831208031963491782148733667589716438817548295838604464198541548010820513922 (-102242598282577414677/25000000000000000000:ℚ) true)

private def tree_adv330B0Span2p104_2 : ChartTree 48 8 :=
  .split 2 false
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.leaf leaf_adv330B0Span2p104_2_0)
          (.split 0 false
            (.leaf leaf_adv330B0Span2p104_2_1)
            (.leaf leaf_adv330B0Span2p104_2_2)))
        (.leaf leaf_adv330B0Span2p104_2_3))
      (.split 1 false
        (.leaf leaf_adv330B0Span2p104_2_4)
        (.split 0 false
          (.leaf leaf_adv330B0Span2p104_2_5)
          (.leaf leaf_adv330B0Span2p104_2_6))))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv330B0Span2p104_2_7)
        (.leaf leaf_adv330B0Span2p104_2_8))
      (.leaf leaf_adv330B0Span2p104_2_9))

private theorem support_adv330B0Span2p104_2 : ∀ j, ((model_adv330B0Span2p104_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p104_2_0_valid : leaf_adv330B0Span2p104_2_0.Valid model_adv330B0Span2p104_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_adv330B0Span2p104_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_2_1_valid : leaf_adv330B0Span2p104_2_1.Valid model_adv330B0Span2p104_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p104_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_2_2_valid : leaf_adv330B0Span2p104_2_2.Valid model_adv330B0Span2p104_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p104_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_2_3_valid : leaf_adv330B0Span2p104_2_3.Valid model_adv330B0Span2p104_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_adv330B0Span2p104_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_2_4_valid : leaf_adv330B0Span2p104_2_4.Valid model_adv330B0Span2p104_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_adv330B0Span2p104_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_2_5_valid : leaf_adv330B0Span2p104_2_5.Valid model_adv330B0Span2p104_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p104_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_2_6_valid : leaf_adv330B0Span2p104_2_6.Valid model_adv330B0Span2p104_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p104_2_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_2_7_valid : leaf_adv330B0Span2p104_2_7.Valid model_adv330B0Span2p104_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p104_2_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_2_8_valid : leaf_adv330B0Span2p104_2_8.Valid model_adv330B0Span2p104_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p104_2_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p104_2_9_valid : leaf_adv330B0Span2p104_2_9.Valid model_adv330B0Span2p104_2 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p104_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) leaf_adv330B0Span2p104_2_9 (by decide +kernel)

private theorem valid_adv330B0Span2p104_2 : tree_adv330B0Span2p104_2.Valid model_adv330B0Span2p104_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p104_2_0_valid,⟨leaf_adv330B0Span2p104_2_1_valid,leaf_adv330B0Span2p104_2_2_valid⟩⟩,leaf_adv330B0Span2p104_2_3_valid⟩,⟨leaf_adv330B0Span2p104_2_4_valid,⟨leaf_adv330B0Span2p104_2_5_valid,leaf_adv330B0Span2p104_2_6_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p104_2_7_valid,leaf_adv330B0Span2p104_2_8_valid⟩,leaf_adv330B0Span2p104_2_9_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p104_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p104_2.orders model_adv330B0Span2p104_2.signs := by
    simpa only [model_adv330B0Span2p104_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p104_2.orders model_adv330B0Span2p104_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p104_2.orders model_adv330B0Span2p104_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p104_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p104_2_0_valid
    · exact cap_adv330B0Span2p104_0_0_valid
    · exact cap_adv330B0Span2p104_0_3_valid
    · exact cap_adv330B0Span2p104_0_1_valid
    · exact cap_adv330B0Span2p104_0_2_valid
    · exact cap_adv330B0Span2p104_0_4_valid
    · exact cap_adv330B0Span2p104_2_6_valid
    · exact cap_adv330B0Span2p104_0_5_valid
  have hExtra : model_adv330B0Span2p104_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p104_2.extra.bound := by
    simp only [model_adv330B0Span2p104_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p104_2.signs i (model_adv330B0Span2p104_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p104_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p104_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p104_2 valid_adv330B0Span2p104_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p104_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p104_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p104_2 p ha hb X h

#print axioms solution
