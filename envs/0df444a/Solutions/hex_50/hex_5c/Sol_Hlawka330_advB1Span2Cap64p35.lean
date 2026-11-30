-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p35
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:57:53.281962+00:00
-- url     : https://prove2.me/submissions/75ed3b3c-7b2f-4196-b906-ac8789e80832

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span2N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridAdverse375BLower330B1Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B1Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span2N128 : supportGridAdverse375BLower330B1Span2N128.Valid (17/12:ℚ) (17/12:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_Hlawka330_advB1Span2Cap64p35_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p35_0_0_valid : cap_Hlawka330_advB1Span2Cap64p35_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p35_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p35_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p35_0_1_valid : cap_Hlawka330_advB1Span2Cap64p35_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p35_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p35_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p35_0_2_valid : cap_Hlawka330_advB1Span2Cap64p35_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p35_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p35_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p35_0_3_valid : cap_Hlawka330_advB1Span2Cap64p35_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p35_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p35_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p35_0_4_valid : cap_Hlawka330_advB1Span2Cap64p35_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p35_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p35_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p35_0_5_valid : cap_Hlawka330_advB1Span2Cap64p35_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p35_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p35_0 : ChartReplay 128 32 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 771456124825368920554891077312073593323525976466399237153625537480794262925073591665665688168856072388656333901601954858036977278864025870244420322034911584163496147730141658434414708881292210411805068828552002335907676138118774925686580219872122439401241007703615197247228804099309447859482506376122170277236029983297623650171102689096839214183035462962242499408632835686102838463648041499468490415234316022567203143900067490958818127527136220450056800484899146700981234862244361074384189472305588388152349782798875517881065049867466269439775429663420164526219012629641688801358143536163916205359511792920516274620649131457181869194454629189549354031159723027809917114519739403888345679967299276102249809630033362706717166456285631583775561662320266592010491583250316978487531594450108423375664288492928946436000885296940109212 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p35_0_0,cap_Hlawka330_advB1Span2Cap64p35_0_1,cap_Hlawka330_advB1Span2Cap64p35_0_2,cap_Hlawka330_advB1Span2Cap64p35_0_3,cap_Hlawka330_advB1Span2Cap64p35_0_4,cap_Hlawka330_advB1Span2Cap64p35_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p35_0_0 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2522200657554636046809816558824596058442296874700020002715483442295003027648052160727726298469086912818040191258633322306357045274494089521360633383340792462876571178590457828290272375867777245240531972566233125260740515248921279390977579460153473 (-2116636001505135518091/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_0_1 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2597714201909529407896094269517281689285410777876414303835300175072918588819289244489504049853341209229399085227705507141481258061088722342667435659717763789418556824112505401402276512018267295093778482540874101131801116314920759516534247773282561 (-2150448219911304896751/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_0_2 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2403417247526735713611809002429102277089929982223426842114688617519868435034635078211906592992414093486978211570149378090209489901506478184093914370999426709946199545942031951565502485457906293540245903948442164022110618289878302958866250966012418 (-1056410960861220556143/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_0_3 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2494861355581994748741421019703318979980358510519661351348631548895499543993123329873278272003910494499372792724168183441082775902493980103298524283904454405301262429312798849510481827437962094471224231119699945681795282785051580491474264585400449 (-1068390261106071504819/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_0_4 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 1614090127391984757777522459796340045814052471734411295378615469985116454805851105899754562428428840618868082024906720668929978204434966442643647209667015401187761134473896489192607855998776709368208836006997966608373252241871733671228827658883329 (-2150482048347566887401/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_0_5 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 1936489172207285396710702582188069015499249609213190636602726171411649803065272930443681936569381594485236271205938441093065345799140378331892657932649566868796371633152841054895143466739561285585369009027161609709662325022653359322650184137031818 (-212112265599950958489/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_0_6 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2626715219963320501047500130490687996560794112402520727193202203706112342416947808728677315051713141993558339900736164254705007020615952634786203839376659227413674721511546461295900989114488775752730611856599242746645811584206339387801130805313669 (-84066602261961773517/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_0_7 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 2723882906766608369682141626623345637797664809929891280607432404791216131263476998061910857719879482404301332413652233592860354547713715369909281843685089378018312567656497977956781893323292357289368826918808759504988887139473355996445666315624579 (-1027344018242642463/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_0_8 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 1891476350074158458427155716947802248287939023645862394113995783515393587019519126303457538853648322730210837004510228029284388419437074336725797463745885427056277979267726724682175234579173833647929631773868861194413305142170074812459083984585219 (-26775160046311557129/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_0_9 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 1501654276400216556366064766722194531204760411648003004914188338322928243103773715986132317635461311010077957856347923069404523603337648893516491764925566983138565936745844798157292900060192402278078044616065430561159218681309867609003115080876547 (-265994412441111529191/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p35_0 : ChartTree 32 6 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p35_0_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p35_0_1))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p35_0_2)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p35_0_3)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p35_0_4))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p35_0_5))))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p35_0_6)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p35_0_7)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p35_0_8)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p35_0_9))))

private theorem support_Hlawka330_advB1Span2Cap64p35_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p35_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p35_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p35_0_0.Valid model_Hlawka330_advB1Span2Cap64p35_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p35_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p35_0_1.Valid model_Hlawka330_advB1Span2Cap64p35_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p35_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p35_0_2.Valid model_Hlawka330_advB1Span2Cap64p35_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p35_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p35_0_3.Valid model_Hlawka330_advB1Span2Cap64p35_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p35_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p35_0_4.Valid model_Hlawka330_advB1Span2Cap64p35_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p35_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p35_0_5.Valid model_Hlawka330_advB1Span2Cap64p35_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p35_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p35_0_6.Valid model_Hlawka330_advB1Span2Cap64p35_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p35_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p35_0_7.Valid model_Hlawka330_advB1Span2Cap64p35_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p35_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_0_8_valid : leaf_Hlawka330_advB1Span2Cap64p35_0_8.Valid model_Hlawka330_advB1Span2Cap64p35_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p35_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_0_9_valid : leaf_Hlawka330_advB1Span2Cap64p35_0_9.Valid model_Hlawka330_advB1Span2Cap64p35_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p35_0_9 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p35_0 : tree_Hlawka330_advB1Span2Cap64p35_0.Valid model_Hlawka330_advB1Span2Cap64p35_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p35_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p35_0_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p35_0_2_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p35_0_3_valid,leaf_Hlawka330_advB1Span2Cap64p35_0_4_valid⟩,leaf_Hlawka330_advB1Span2Cap64p35_0_5_valid⟩⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p35_0_6_valid,⟨leaf_Hlawka330_advB1Span2Cap64p35_0_7_valid,⟨leaf_Hlawka330_advB1Span2Cap64p35_0_8_valid,leaf_Hlawka330_advB1Span2Cap64p35_0_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p35_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p35_0.orders model_Hlawka330_advB1Span2Cap64p35_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p35_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p35_0.orders model_Hlawka330_advB1Span2Cap64p35_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p35_0.orders model_Hlawka330_advB1Span2Cap64p35_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p35_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p35_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p35_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p35_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p35_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p35_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p35_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p35_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p35_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p35_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p35_0.signs i (model_Hlawka330_advB1Span2Cap64p35_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p35_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p35_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p35_0 valid_Hlawka330_advB1Span2Cap64p35_0

private def model_Hlawka330_advB1Span2Cap64p35_1 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p35_1_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 171359119825889126465781950875560436211614723418150654635547953258031185020299576213425204016341877317605901684049759384167136992163650500619492959266814742814343711837877265987686718989787078691445255676862150406178 (-1000763541041610578751/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p35_1 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p35_1_0

private theorem support_Hlawka330_advB1Span2Cap64p35_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p35_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p35_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p35_1_0.Valid model_Hlawka330_advB1Span2Cap64p35_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p35_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p35_1 : tree_Hlawka330_advB1Span2Cap64p35_1.Valid model_Hlawka330_advB1Span2Cap64p35_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p35_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p35_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p35_1.orders model_Hlawka330_advB1Span2Cap64p35_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p35_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p35_1.orders model_Hlawka330_advB1Span2Cap64p35_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p35_1.orders model_Hlawka330_advB1Span2Cap64p35_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p35_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p35_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p35_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p35_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p35_1.signs i (model_Hlawka330_advB1Span2Cap64p35_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p35_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p35_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p35_1 valid_Hlawka330_advB1Span2Cap64p35_1

private def model_Hlawka330_advB1Span2Cap64p35_2 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p35_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 171359119825889117662034086705820793349271201181123436723680182970264901379033121891978996265258263908434435913813255286410079470747314541111311138528496016735495964742888201921399496246830732974452568971235123757090 (-250190883782561943267/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p35_2 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB1Span2Cap64p35_2_0

private theorem support_Hlawka330_advB1Span2Cap64p35_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p35_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p35_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p35_2_0.Valid model_Hlawka330_advB1Span2Cap64p35_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB1Span2Cap64p35_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p35_2 : tree_Hlawka330_advB1Span2Cap64p35_2.Valid model_Hlawka330_advB1Span2Cap64p35_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB1Span2Cap64p35_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p35_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p35_2.orders model_Hlawka330_advB1Span2Cap64p35_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p35_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p35_2.orders model_Hlawka330_advB1Span2Cap64p35_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p35_2.orders model_Hlawka330_advB1Span2Cap64p35_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p35_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB1Span2Cap64p35_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p35_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p35_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p35_2.signs i (model_Hlawka330_advB1Span2Cap64p35_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p35_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p35_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p35_2 valid_Hlawka330_advB1Span2Cap64p35_2
private def cap_Hlawka330_advB1Span2Cap64p35_3_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p35_3_1_valid : cap_Hlawka330_advB1Span2Cap64p35_3_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p35_3_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p35_3_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p35_3_2_valid : cap_Hlawka330_advB1Span2Cap64p35_3_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p35_3_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p35_3 : ChartReplay 128 19 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 399216504875822120511013601231614305476130826622672064979220476565496125499359239768458571596196834069743175958307537868252400890497619205635449405854785949441516872783374570077550077615929888591145660211933705116372268538872307808444688519288795299654788822017230560921384881920442012504138695250941252057058014264653949754552548141593895354986496295641085530146082234379529614766273447001127290208747407967245415921589923577648213177805529394808241995150037086090888945643726392375144481612 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p35_0_0,cap_Hlawka330_advB1Span2Cap64p35_3_1,cap_Hlawka330_advB1Span2Cap64p35_3_2,cap_Hlawka330_advB1Span2Cap64p35_0_1,cap_Hlawka330_advB1Span2Cap64p35_0_2,cap_Hlawka330_advB1Span2Cap64p35_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p35_3_0 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 2441784038837065519042379849907893535764674427276027921907499387163155351520031964436662758990749009911880960691636869804416675500866295272086662842061428143598857831516917980154887562487637014244201076850059062516875480412121551633234037532127361 (-528818885370045818607/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_3_1 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 2169419117539095409422148818762957774298002663584173618249659862553348097250120441267771207346257532861876241601130532540586489515156677392298206495311100611907192025958601346259197497842232263551902780888091195748051062660182735908835309747761408 (-1075861681346269154517/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_3_2 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 2818520186280344457857783519791000251132048207665755569009863768178894310563954473312088472126005737439484107189435279702245524576122443622845937978865501218087211490441390265522260477382693254317264923019374796545800316790982909157610531937747203 (-2132431800623169704211/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_3_3 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 2172369870207233167187249517588295560223534651026167923534113556762136823826109983954002155174997956973061376721189674654839869028672455037542146090375887286906038616249192986415698571502801310422021918761211514785066477582718189833228840674803971 (-1053436976432444340027/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p35_3_4 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 1760341797749779973064614988311479614837194179147774832359811146598664004665252628529968295987497135011844206298714841944680896107329804898607616099217010691368430502296742368926926125975692839363561715912265648938467213400237005678575337938690307 (-2151899666542104995751/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p35_3 : ChartTree 19 6 :=
  .split 0 false
    (.split 1 true
      (.leaf leaf_Hlawka330_advB1Span2Cap64p35_3_0)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p35_3_1))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p35_3_2)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p35_3_3)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p35_3_4)))

private theorem support_Hlawka330_advB1Span2Cap64p35_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p35_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p35_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p35_3_0.Valid model_Hlawka330_advB1Span2Cap64p35_3 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p35_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_3_1_valid : leaf_Hlawka330_advB1Span2Cap64p35_3_1.Valid model_Hlawka330_advB1Span2Cap64p35_3 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p35_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_3_2_valid : leaf_Hlawka330_advB1Span2Cap64p35_3_2.Valid model_Hlawka330_advB1Span2Cap64p35_3 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p35_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_3_3_valid : leaf_Hlawka330_advB1Span2Cap64p35_3_3.Valid model_Hlawka330_advB1Span2Cap64p35_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p35_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p35_3_4_valid : leaf_Hlawka330_advB1Span2Cap64p35_3_4.Valid model_Hlawka330_advB1Span2Cap64p35_3 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p35_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p35_3_4 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p35_3 : tree_Hlawka330_advB1Span2Cap64p35_3.Valid model_Hlawka330_advB1Span2Cap64p35_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB1Span2Cap64p35_3_0_valid,leaf_Hlawka330_advB1Span2Cap64p35_3_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p35_3_2_valid,⟨leaf_Hlawka330_advB1Span2Cap64p35_3_3_valid,leaf_Hlawka330_advB1Span2Cap64p35_3_4_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p35_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p35_3.orders model_Hlawka330_advB1Span2Cap64p35_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p35_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p35_3.orders model_Hlawka330_advB1Span2Cap64p35_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p35_3.orders model_Hlawka330_advB1Span2Cap64p35_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p35_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p35_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p35_3_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p35_3_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p35_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p35_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p35_0_3_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p35_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p35_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p35_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p35_3.signs i (model_Hlawka330_advB1Span2Cap64p35_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p35_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p35_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p35_3 valid_Hlawka330_advB1Span2Cap64p35_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p35_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p35_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p35_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p35_3 p ha hb X h

#print axioms solution
