-- Prove2me | solution 1 for Hlawka330.advB0Span2p117
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:37:33.974625+00:00
-- url     : https://prove2.me/submissions/f1f529f9-1580-4985-8ee2-3283b28149da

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
private def cap_adv330B0Span2p117_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p117_0_0_valid : cap_adv330B0Span2p117_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p117_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p117_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p117_0_1_valid : cap_adv330B0Span2p117_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p117_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p117_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p117_0_2_valid : cap_adv330B0Span2p117_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p117_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p117_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p117_0_3_valid : cap_adv330B0Span2p117_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p117_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p117_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p117_0_4_valid : cap_adv330B0Span2p117_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p117_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p117_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p117_0_5_valid : cap_adv330B0Span2p117_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p117_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p117_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p117_0_6_valid : cap_adv330B0Span2p117_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p117_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p117_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p117_0_7_valid : cap_adv330B0Span2p117_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p117_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p117_0 : ChartReplay 64 86 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 708909848157222883850355768803401785983743689471046477921067161487487430414283777995406538560137900647352028457225453732850977342539946482160064051673582188468746739832775180105969850092854350139453894742013899080160676241224813441231229893986717022232342301569332470687419947074413469498338618312514950422137622785206012357619120931884485012764288222610308697626381210766716151678297696000000001407602430951281047739631510413236091522676999111650342431650802783312504300585749672043548698944602494605756372902154910867922114481863669335693063509063977763769671391561391008147392874373531803397768445082413543902325621086363369035100798086392231526747848794307722568911289363738591763531902343598432354542575127696140575085034638014598569621069521507282925555550700058767296564031802197246964237612436322766118339434518925299664944069596484235421279323793290015565979428845782733851922539630056445312221142947093281786992160131030084671822457873134497559293972858673582023250347462412827753089915727937042884438401445850708617321387350273695285947561412145200636989986674429615596425819100197322117196652321203579568570335455880737765120890016814481750500446803657168192371613250068676607473146431637564581855404120623986355669567096921225253403023474770838312893604988774941932134542477572848005324507868500847059470802604214107764196682996613105956166860311710486896674652502052985287037681030129056582148425989340159990774150488706659152283106498789467530013586243471767465203076986060384505612400292688445281540963330852148996126622457883702071235172170788103012260166484242264102677602682304516726934247846404860409234886205118283684593116212414550637991940251054339296055632192438315260910235183401048908227641736603649475641935618369041797857462176068003290859014747661925854949820915476666277537372658837132266604345243856896001716575481611599950332729608731676123027058587508399967885864203959545584043849593942458591377196622818987151047716530349711141062278642996685652045003469792977951690501706878291844832006231629106601071697757042122249879528559065436309208812494361174032303169557268605683427764467816907071548143200393250445777412164261901018249787425169608056584151312712110631594720830606604238646115651772 j.val
  caps := ![cap_adv330B0Span2p117_0_0,cap_adv330B0Span2p117_0_1,cap_adv330B0Span2p117_0_2,cap_adv330B0Span2p117_0_3,cap_adv330B0Span2p117_0_4,cap_adv330B0Span2p117_0_5,cap_adv330B0Span2p117_0_6,cap_adv330B0Span2p117_0_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p117_0_0 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3641517419246990655593682329631093786433525288547073119636862623484973687624731942510711406535954019228622198473971099441840899325788217959332940143677690201901370180789601758312007900435978170074320649000744082501273058818726977720355851811524864 (-1048545072482125820469/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_1 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3458281658931089930292809780345479456008874817917852426636535728263148852339271914256670909981598741516911242882924630448090096953465579343690771624373188241993504585737471953726421075391895004638651477310302789166417991641912851047001026879193344 (-398313534124820949/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_2 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3561203738002227710479183113955787849561873727552055157420924319069439686566843875310319216913970548777491910412303726702862059684995123163176547015309178915795325817253018205683962340500582722559319312931794163894839627184249892432799411005874305 (-2050838778707770467/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_3 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3609315910547005740538179673950024984933502411662979555761390333252804990160627217402466570022786049810496493759212913933095062025824390767724233785959087409434195715949790303299734603222819764345884963308683227807729598226675789125467789779247233 (-2078545852040124111/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_4 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3574912394268287618330869948514450733523273161639161173817365026390493989717304801226742198812238195207292383521855264313704451621113378035283881405510463809531709808556080507338651048683226437901149594620986224130024004544162907119891596871631106 (-8041927234103013/1953125000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_5 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2670840987801421998545852956643566106554752889286636313044449915269144622164013338944507988530015418707309928671815342074227933188773776181759744654785182055133766851244901098878605783126088957750981043222738318146009730681464128958714687271530625 (-1042423050535344818433/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_6 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3032107029197244110514736786831025763815566610205132099525108473401174545346653616625525907554649109148586890135408545942287874823057622107705088177222172243497169220864148704730004344437754489610838528502470487620740728663720079384993744546848897 (-521939823169018945749/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_7 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3568578483824198698800533470628805484775144603649433525840521368377873724773511346484837306341796718851164422449530444443765070566404984338221184008487121480055488097573427311968931225830960895741172610031314361564696474811664934387138364400779395 (-1027542934587574569/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_8 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3462680855406250725104891570404779717140121944794940169998119579262264990295822928710958614127823251079271930338884073887202874207993047302507210890627029382556845618922722230895976423333790464364513642453605394475483634203502633571861466272399491 (-997050553427742861/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_9 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3158439959956663523914692962172137779934656131311750904428808657979474099207385009900619062512610314274897014939731160171557165644588391683407113926290159799412998844823197940916923233084028051071400537031211292755834863801447393022253916755751172 (-2060687110272902741217/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_10 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3219368316710750177264656678625654882860887884788969391225741385648619492055432041093790761815096668874831806878307936203721353078232494019864183668563398141330458751455763540865003862082527576400145430574681083241744424636296683469875308056523012 (-2055123617899105933779/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_11 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1862953345305024859053307795633403011167216121032468383208753585816965992180337190512042956954140642474094378546763062811312616960415269308958028000928617759392242911173391373465015721492276608489912482463873619951024359377436630952823151566999812 (-1044022317450124096911/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_12 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3534014518448189374210193491503646824367383837285712581741358845045196726412770706657420503004719286567692714382846474420428133116457734355459633767374241530365466983251867588546952695989480873245685594427235581680889803846645056013445952240189571 (-1017590496807195199623/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_13 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3219586668136496061665121060052747764482379940998203718074281227777860663779398514064108412339779401269062261142091355645842455684324402787956495800006692756872849313110731409552904634030253010270988647700286359436413644271830733209009406203011203 (-1035011342884650754719/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_14 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2888485317500728321807891341325421497858726555819695487386704726134976032154927463401936456269465929061863216852675845300943746804412707627294051279933181646838814360468045910605001726256304153837316700296131120382679475305934144243562728209088772 (-1032257547080765576457/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_15 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1842965164587594399486719345703413477010868623060050565226754047385834859359814458795994853017560312029759065355600685410608869973216058137778123666414680016041964038539959541445104187547745867717501009413895300798735661812736227579598910923538692 (-2094814821680911100067/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_16 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2695067915896722887059653644023884215264171982305443788268157934091511004074736377934724134362948944399245690553161733081497224033312365944877627661836199649749553771693429226261116709624259382265300711664447192558216565845460929050393945533362436 (-409644785405235929199/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_17 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1473250931233834738911634126881541252335133672208871930735675060462369082578707882544785858500465667949052449093775223671460923566905539852314275462553769923479386943660485293582278434471133214660801158993745205106181040306497696666469059133952260 (-2093552086337301994017/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_18 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3549528539621951864583875229886309801122809001826373034044788182430240867663657391855357402898670320737291483267068604760447071376366044562251952428672478310567708672374420264341084668954428312128227233737500619144695150946004969260543460914270337 (-2044115230204965867/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_19 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3006431631247988667422044278788497440985318938995905223271377416617594186623243765501164912908945022152836344366267021415328622971581659337514867974876377540305832230935689413407871495878672276877558137608903613965812663922139899144379822094954627 (-1992996298172539026687/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_20 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2717824650997298490176264646399236363074385338690017413675056391904531650802107930756398795347614127423899719598808402931161687432610541473734280996157107953291785277177205084972650190600395474383661917249404227683911890727133016847108814841421962 (-128361790953881046291/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p117_0_21 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1460920131590762305989331377062930661978891573720007875642860588000206909328714756006898388601981006401855868677248341606317730701353284488347104060220878444590589172594671931779619787689118639716054951694318658876928333057367064479364001630396676 (-1041371791376721833079/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p117_0 : ChartTree 86 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 1 true
              (.leaf leaf_adv330B0Span2p117_0_0)
              (.leaf leaf_adv330B0Span2p117_0_1))
            (.leaf leaf_adv330B0Span2p117_0_2))
          (.leaf leaf_adv330B0Span2p117_0_3))
        (.split 2 false
          (.split 1 true
            (.leaf leaf_adv330B0Span2p117_0_4)
            (.leaf leaf_adv330B0Span2p117_0_5))
          (.leaf leaf_adv330B0Span2p117_0_6)))
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.leaf leaf_adv330B0Span2p117_0_7)
            (.leaf leaf_adv330B0Span2p117_0_8))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_adv330B0Span2p117_0_9)
              (.leaf leaf_adv330B0Span2p117_0_10))
            (.leaf leaf_adv330B0Span2p117_0_11)))
        (.split 0 true
          (.split 1 true
            (.leaf leaf_adv330B0Span2p117_0_12)
            (.leaf leaf_adv330B0Span2p117_0_13))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_adv330B0Span2p117_0_14)
              (.leaf leaf_adv330B0Span2p117_0_15))
            (.split 1 true
              (.leaf leaf_adv330B0Span2p117_0_16)
              (.leaf leaf_adv330B0Span2p117_0_17))))))
    (.split 0 false
      (.leaf leaf_adv330B0Span2p117_0_18)
      (.split 0 true
        (.leaf leaf_adv330B0Span2p117_0_19)
        (.split 2 false
          (.leaf leaf_adv330B0Span2p117_0_20)
          (.leaf leaf_adv330B0Span2p117_0_21))))

private theorem support_adv330B0Span2p117_0 : ∀ j, ((model_adv330B0Span2p117_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p117_0_0_valid : leaf_adv330B0Span2p117_0_0.Valid model_adv330B0Span2p117_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_adv330B0Span2p117_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_1_valid : leaf_adv330B0Span2p117_0_1.Valid model_adv330B0Span2p117_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p117_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_2_valid : leaf_adv330B0Span2p117_0_2.Valid model_adv330B0Span2p117_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv330B0Span2p117_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_3_valid : leaf_adv330B0Span2p117_0_3.Valid model_adv330B0Span2p117_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p117_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_4_valid : leaf_adv330B0Span2p117_0_4.Valid model_adv330B0Span2p117_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv330B0Span2p117_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_5_valid : leaf_adv330B0Span2p117_0_5.Valid model_adv330B0Span2p117_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p117_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_6_valid : leaf_adv330B0Span2p117_0_6.Valid model_adv330B0Span2p117_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_adv330B0Span2p117_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_7_valid : leaf_adv330B0Span2p117_0_7.Valid model_adv330B0Span2p117_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_adv330B0Span2p117_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_8_valid : leaf_adv330B0Span2p117_0_8.Valid model_adv330B0Span2p117_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv330B0Span2p117_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_9_valid : leaf_adv330B0Span2p117_0_9.Valid model_adv330B0Span2p117_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_adv330B0Span2p117_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_10_valid : leaf_adv330B0Span2p117_0_10.Valid model_adv330B0Span2p117_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p117_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_11_valid : leaf_adv330B0Span2p117_0_11.Valid model_adv330B0Span2p117_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_adv330B0Span2p117_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_12_valid : leaf_adv330B0Span2p117_0_12.Valid model_adv330B0Span2p117_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_adv330B0Span2p117_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_13_valid : leaf_adv330B0Span2p117_0_13.Valid model_adv330B0Span2p117_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv330B0Span2p117_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_14_valid : leaf_adv330B0Span2p117_0_14.Valid model_adv330B0Span2p117_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_adv330B0Span2p117_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_15_valid : leaf_adv330B0Span2p117_0_15.Valid model_adv330B0Span2p117_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p117_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_16_valid : leaf_adv330B0Span2p117_0_16.Valid model_adv330B0Span2p117_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false) leaf_adv330B0Span2p117_0_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_17_valid : leaf_adv330B0Span2p117_0_17.Valid model_adv330B0Span2p117_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true) leaf_adv330B0Span2p117_0_17 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_18_valid : leaf_adv330B0Span2p117_0_18.Valid model_adv330B0Span2p117_0 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) leaf_adv330B0Span2p117_0_18 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_19_valid : leaf_adv330B0Span2p117_0_19.Valid model_adv330B0Span2p117_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv330B0Span2p117_0_19 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_20_valid : leaf_adv330B0Span2p117_0_20.Valid model_adv330B0Span2p117_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv330B0Span2p117_0_20 (by decide +kernel)
private theorem leaf_adv330B0Span2p117_0_21_valid : leaf_adv330B0Span2p117_0_21.Valid model_adv330B0Span2p117_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p117_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv330B0Span2p117_0_21 (by decide +kernel)

private theorem valid_adv330B0Span2p117_0 : tree_adv330B0Span2p117_0.Valid model_adv330B0Span2p117_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p117_0_0_valid,leaf_adv330B0Span2p117_0_1_valid⟩,leaf_adv330B0Span2p117_0_2_valid⟩,leaf_adv330B0Span2p117_0_3_valid⟩,⟨⟨leaf_adv330B0Span2p117_0_4_valid,leaf_adv330B0Span2p117_0_5_valid⟩,leaf_adv330B0Span2p117_0_6_valid⟩⟩,⟨⟨⟨leaf_adv330B0Span2p117_0_7_valid,leaf_adv330B0Span2p117_0_8_valid⟩,⟨⟨leaf_adv330B0Span2p117_0_9_valid,leaf_adv330B0Span2p117_0_10_valid⟩,leaf_adv330B0Span2p117_0_11_valid⟩⟩,⟨⟨leaf_adv330B0Span2p117_0_12_valid,leaf_adv330B0Span2p117_0_13_valid⟩,⟨⟨leaf_adv330B0Span2p117_0_14_valid,leaf_adv330B0Span2p117_0_15_valid⟩,⟨leaf_adv330B0Span2p117_0_16_valid,leaf_adv330B0Span2p117_0_17_valid⟩⟩⟩⟩⟩,⟨leaf_adv330B0Span2p117_0_18_valid,⟨leaf_adv330B0Span2p117_0_19_valid,⟨leaf_adv330B0Span2p117_0_20_valid,leaf_adv330B0Span2p117_0_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p117_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p117_0.orders model_adv330B0Span2p117_0.signs := by
    simpa only [model_adv330B0Span2p117_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p117_0.orders model_adv330B0Span2p117_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p117_0.orders model_adv330B0Span2p117_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p117_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p117_0_0_valid
    · exact cap_adv330B0Span2p117_0_1_valid
    · exact cap_adv330B0Span2p117_0_2_valid
    · exact cap_adv330B0Span2p117_0_3_valid
    · exact cap_adv330B0Span2p117_0_4_valid
    · exact cap_adv330B0Span2p117_0_5_valid
    · exact cap_adv330B0Span2p117_0_6_valid
    · exact cap_adv330B0Span2p117_0_7_valid
  have hExtra : model_adv330B0Span2p117_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p117_0.extra.bound := by
    simp only [model_adv330B0Span2p117_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p117_0.signs i (model_adv330B0Span2p117_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p117_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p117_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p117_0 valid_adv330B0Span2p117_0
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,true,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p117_0 p ha hb X h

#print axioms solution
