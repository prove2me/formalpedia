-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p52
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:08:51.217781+00:00
-- url     : https://prove2.me/submissions/01f301cc-178e-415d-8d3a-35a9ed78f875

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
private def cap_Hlawka330_advB1Span2Cap64p52_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p52_0_0_valid : cap_Hlawka330_advB1Span2Cap64p52_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p52_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p52_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p52_0_1_valid : cap_Hlawka330_advB1Span2Cap64p52_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p52_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p52_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p52_0_2_valid : cap_Hlawka330_advB1Span2Cap64p52_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p52_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p52_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p52_0_3_valid : cap_Hlawka330_advB1Span2Cap64p52_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p52_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p52_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p52_0_4_valid : cap_Hlawka330_advB1Span2Cap64p52_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p52_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p52_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p52_0_5_valid : cap_Hlawka330_advB1Span2Cap64p52_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p52_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p52_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p52_0_6_valid : cap_Hlawka330_advB1Span2Cap64p52_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p52_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p52_0 : ChartReplay 128 43 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 797618566424618842121649887263529123599713724308768835281171329091425446851109418677361068834111053321588268395765181308090872582838021216059306344334039784463751168547988374964871545106441551159155231047856665131323261001349881863052814650628324215755366567447635424920812473958118765207571043841256538264211327347191891483373092593212133637158779902077557586143528914625873591636832662127129974180261703880193879036772505703660194927314160197480942764153704932244049146492127930069554404696466525891874031192494128927495110043455769361584145161744288593873019755343309192277371113225478394233824174364734336629304192334292950628743120468995337831869726809385793631144387288399376234810677558122464982403574587009346978788270879367081936740645589871453773451781997897023534715229689308758842637964396808422553481656252214750423444326605600872192866896569894054672062681596174658129273184297765073908148616876578968180095517140372199297826126576410640222238622197435400901513931815243586987797794994114240454721411261945936551138174135191114194156001383285056686279404935593349075608338950307340742612080889822153 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p52_0_0,cap_Hlawka330_advB1Span2Cap64p52_0_1,cap_Hlawka330_advB1Span2Cap64p52_0_2,cap_Hlawka330_advB1Span2Cap64p52_0_3,cap_Hlawka330_advB1Span2Cap64p52_0_4,cap_Hlawka330_advB1Span2Cap64p52_0_5,cap_Hlawka330_advB1Span2Cap64p52_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p52_0_0 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 328884653306317119705128431514531463613770400421433896393313162400475386848299831076539665737219067158356155504780840798426577953136871214946118466204718078898145452994726572059014936712273339074894303832477020201638897339927722045990121477386496 (-530729319640769563617/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_0_1 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 3464203949718604804474153454791252249584406547796872487637208167583050898827296202554469673875699544753780430990713293962226832250515583389762820594352252479135834352459170218164921029424604074723210410749403697987675207054377451631466570869502082 (-1034159713919672209701/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_0_2 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 470840246990278823891065262226555785218001982760685058688785672191994611867184090368754211529794283501054057219340994939769955228898830437280717263411032605269217669145542023122626610036359989685292004220709080931056248736799508460452461796131072 (-131283374452111860759/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_0_3 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 1548939875624629838260884398029769727913158613922005731536486927579500760972615239879223227685185097378533496577346675629802355371613079045545469445643119170314382973245766477693175236038434111501453320976549696178053361556242045104692135963910272 (-2558497512955042689/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_0_4 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 976068329288005186544450887901390624798714810829497543010655363900948281297861873562340381808328619212306680917033761055984441160867649444910950458636041314838277445431226029832520192516964057422857367912709730680056242292211370608016849444569344 (-6684830215234553277/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_0_5 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 1196846782052352982321732705135121850821476402508389096947435352617248010597587892763083177733712250153710974515628334038116936131406676317234545367102920270384753509338869507410119116235997249086326605249690103018185152926136583208527468296093826 (-2147428454666065868673/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_0_6 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 1321133101225644061969439236651200204954197896970921526964210591003159077100977571916854012093768362289038102913328131412066252412388643372978105110738091924459249525794926578407963872980796852717786627721239579673766689256060314179401641039745154 (-8492221885822419/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_0_7 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 1015216658774344653753006777960984498295907938360430286956984549850601121768768839758406407452226022698265487816873942313143023148905490098661569265931917889345225833743804374342472447583862517123419028996680957833195793308612461202203605100347522 (-535391544794516837487/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_0_8 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 1203475700041233625662329616950619576520872516682916889787805645742713443471272509795704764426865068505451494390775519397900992392892270507998694783360022892992586826514884528028421296453560741740270788493289005644281529072079852769887167498403970 (-6720712185826120317/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_0_9 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 2029469945026146328364774456804674752205971019172375905155189791683005063445019512697720492035144681010990309126767489210247256936521648747066187662021076928123255094569038974046632627452840623226793680237623135695886650300190661722124491654848642 (-42653547740999352021/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_0_10 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 1430168473232095621077409649342021104021421716162324679948870899428632504360704696705120005673083495519926695968527509121953796381759471231430898231760503505570082777656960816847270561877810408554142967674391741660731928301713554560859247660703874 (-1068355120459760374659/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p52_0 : ChartTree 43 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_0_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_0_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_0_2)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_0_3)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_0_4)
          (.split 2 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p52_0_5)
            (.split 2 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_0_6)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_0_7))))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p52_0_8)))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p52_0_9)
      (.leaf leaf_Hlawka330_advB1Span2Cap64p52_0_10))

private theorem support_Hlawka330_advB1Span2Cap64p52_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p52_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p52_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p52_0_0.Valid model_Hlawka330_advB1Span2Cap64p52_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p52_0_1.Valid model_Hlawka330_advB1Span2Cap64p52_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p52_0_2.Valid model_Hlawka330_advB1Span2Cap64p52_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p52_0_3.Valid model_Hlawka330_advB1Span2Cap64p52_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p52_0_4.Valid model_Hlawka330_advB1Span2Cap64p52_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p52_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p52_0_5.Valid model_Hlawka330_advB1Span2Cap64p52_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p52_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p52_0_6.Valid model_Hlawka330_advB1Span2Cap64p52_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p52_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p52_0_7.Valid model_Hlawka330_advB1Span2Cap64p52_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p52_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_0_8_valid : leaf_Hlawka330_advB1Span2Cap64p52_0_8.Valid model_Hlawka330_advB1Span2Cap64p52_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_0_9_valid : leaf_Hlawka330_advB1Span2Cap64p52_0_9.Valid model_Hlawka330_advB1Span2Cap64p52_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p52_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_0_10_valid : leaf_Hlawka330_advB1Span2Cap64p52_0_10.Valid model_Hlawka330_advB1Span2Cap64p52_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p52_0_10 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p52_0 : tree_Hlawka330_advB1Span2Cap64p52_0.Valid model_Hlawka330_advB1Span2Cap64p52_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p52_0_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p52_0_2_valid,leaf_Hlawka330_advB1Span2Cap64p52_0_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_0_4_valid,⟨leaf_Hlawka330_advB1Span2Cap64p52_0_5_valid,⟨leaf_Hlawka330_advB1Span2Cap64p52_0_6_valid,leaf_Hlawka330_advB1Span2Cap64p52_0_7_valid⟩⟩⟩,leaf_Hlawka330_advB1Span2Cap64p52_0_8_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p52_0_9_valid,leaf_Hlawka330_advB1Span2Cap64p52_0_10_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p52_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p52_0.orders model_Hlawka330_advB1Span2Cap64p52_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p52_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p52_0.orders model_Hlawka330_advB1Span2Cap64p52_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p52_0.orders model_Hlawka330_advB1Span2Cap64p52_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p52_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p52_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p52_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p52_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p52_0.signs i (model_Hlawka330_advB1Span2Cap64p52_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p52_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p52_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p52_0 valid_Hlawka330_advB1Span2Cap64p52_0
private def cap_Hlawka330_advB1Span2Cap64p52_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p52_1_2_valid : cap_Hlawka330_advB1Span2Cap64p52_1_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p52_1_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p52_1 : ChartReplay 128 20 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 18810630068724037587450919766900252439590138108469207521709483426593791888228628933712505699317179588872833804838144454265145397422740613893341446341343628660432120726830178822114416168817171209719699317333173586267972018943125254995139734416800587864469352119196628251225695727211425197934728141707664820650236831512379208856696121807864861938860245586040182085505443578518450845334002700477605564088312312712896692923482520602159715139014331802855245611606234875082219043239550089143580461685077271916960248441469804 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p52_0_0,cap_Hlawka330_advB1Span2Cap64p52_0_1,cap_Hlawka330_advB1Span2Cap64p52_1_2,cap_Hlawka330_advB1Span2Cap64p52_0_2,cap_Hlawka330_advB1Span2Cap64p52_0_5,cap_Hlawka330_advB1Span2Cap64p52_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p52_1_0 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 681084278827931868977852300201208617973720961454555073981935930194874655944759098414726374029628687345800765069436459519196244948189051446825988344579277181331927017263350880411448233805937592370884811235483539695086045808205300987144496858513664 (-424042518075336852669/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_1_1 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 3584784024979127319225401515649093395725986174163136088839052113797964268303417326589284705161652997913347556817684145696570085368035389923134924821035885917634119086961331439700876444496172016661230237201618714829308136632636484355270835983171714 (-103220913863303884359/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_1_2 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 2145992142800290531819147346129187448123565171338932810284738424701305529306067220043878651751795776340218914245212875461139632182462510056498960785294101811996379052681305010865208896434841528210262407692369621257002953463444255803648667266408578 (-2094560956548289019571/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_1_3 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 1266692982984063421957129217798892055000359105831288429592183578363247889273956418215984828143579359360165544680494121157214266323298358530362307034740025892174055282995042493573410829029970265795930657316344785538422602620129353326814051533021314 (-1063651672527569673297/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_1_4 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 2936628407753052363249967678474544828603276527596745669275295132276608968437663509565965622400539890339555542721131742690658460139635994951293968535658662299044641381340798286819751625594417669885627083005305693517030967190013010315768844112015490 (-2102753214327083527971/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_1_5 : ReplayLeaf 20 6 := (decodeReplayLeaf 16 1909807841768194694170670071623815406591142019339281630619093405903606738557315705307572133133468290185231998589188261662265237628771992898648098151356861130057286500832938184708393871230049876580822295954387024974873620516323677279938894331961474 (-2150732159610563631/500000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p52_1 : ChartTree 20 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_1_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_1_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p52_1_2))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p52_1_3)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p52_1_4)))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p52_1_5)

private theorem support_Hlawka330_advB1Span2Cap64p52_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p52_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p52_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p52_1_0.Valid model_Hlawka330_advB1Span2Cap64p52_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p52_1_1.Valid model_Hlawka330_advB1Span2Cap64p52_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p52_1_2.Valid model_Hlawka330_advB1Span2Cap64p52_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p52_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p52_1_3.Valid model_Hlawka330_advB1Span2Cap64p52_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_1_4_valid : leaf_Hlawka330_advB1Span2Cap64p52_1_4.Valid model_Hlawka330_advB1Span2Cap64p52_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_1_5_valid : leaf_Hlawka330_advB1Span2Cap64p52_1_5.Valid model_Hlawka330_advB1Span2Cap64p52_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p52_1_5 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p52_1 : tree_Hlawka330_advB1Span2Cap64p52_1.Valid model_Hlawka330_advB1Span2Cap64p52_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p52_1_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p52_1_2_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p52_1_3_valid,leaf_Hlawka330_advB1Span2Cap64p52_1_4_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p52_1_5_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p52_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p52_1.orders model_Hlawka330_advB1Span2Cap64p52_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p52_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p52_1.orders model_Hlawka330_advB1Span2Cap64p52_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p52_1.orders model_Hlawka330_advB1Span2Cap64p52_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p52_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p52_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p52_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p52_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p52_1.signs i (model_Hlawka330_advB1Span2Cap64p52_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p52_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p52_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p52_1 valid_Hlawka330_advB1Span2Cap64p52_1
private def cap_Hlawka330_advB1Span2Cap64p52_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p52_2_2_valid : cap_Hlawka330_advB1Span2Cap64p52_2_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p52_2_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p52_2_8 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3620062366633/5000000000000:ℚ),(13825311/50000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p52_2_8_valid : cap_Hlawka330_advB1Span2Cap64p52_2_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p52_2_8) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p52_2_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909255266633/5000000000000:ℚ),(24705397/50000000:ℚ),(17161367/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p52_2_9_valid : cap_Hlawka330_advB1Span2Cap64p52_2_9.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p52_2_9) (p:=(67/20:ℚ)) (caps:=![⟨(3814654702979/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(3814654702979/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p52_2 : ChartReplay 128 139 10 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1463482873879753520124524275935317178779947526813304007571502291444107836779650778942549584873461575091834495921899890689641485882807225590223012962212581076063591993903568291721782517714892375847725212653997012684146056304786247557503063707478002976700237155399175955193532486296355535135287806141513767765384113565206050066383079220792782705225937638786658938909917298191325037770558076196041502318475311408896885428389561432372850904060519340731202463947058511769419805985501635790744512562275712261992141090375245995264631223726697642447914869012529967932066598796360111186592390113364495639330558366439410285819310594655297657495765892004648988941965635302613758525137383176132742032379503531222675499815690604772540224171238679565938392191859615203365995327027821813431704416264792227837642975793741865233268831764815027797980687262930339822369650670312957560656032392878202255204868978057826190972444660017100560783772856840038463541981599275658829870759574038060967535277626484984954256437280901402986026978117639417596081661753439054048102538360477304076453920951632808911505483374744644606255291887001681130128143508058784702503289879099230140554973042966573904173301157046834061349174294773917962810955338793382399000913414576898172820100447968578420049825551493261519123613125763206611381787028248804974212343026891360909375728169008663235524823740090520123973035133223098969755114596028594788046910453815566770881667363919746436824501079751881994972261839416115375393732346421588034837280093512750384434380216158293183776979196007381412609499843717703121385594583504324069293834701537570785634217529034676203280929461073149484746810689116054110771716704491027853785397696919424084540022190537458122840137301724995782047377286225231093859498959712985845205912315546415558175608265884843437606344996137407910215827413733745535339933841607878116835690898644103837711391827656228519548003158445799023109750872302960480597103547858653497500406075005379464625877196459920987120386245775165537990345343357436679888379977765763769424208947474234446738385746532191559686201859183305542273999435574223420781369441357781769369813870644764612148529425785879933851006876114772114469862766822643363048534256425910725264571511650162986894333683743568318674130255488833369203948126652058132146789388075451944771177715756443120485799971617196326266753371478464095371110053356341930301369385113669024658184307357769096066800170749099425637605912349601658461147902139917687359486168597536131936324554799689331488940242250714011175699890979123284632740031932352951138531412619080125553877648487880374389747859342848917266555693951344495487122284629326160922005867935925668160037789605173325345649975161981613675916559626989359839607268436028960105988505650527602831518987693868755776389945632343132337609625960664752879327292733819631349172706002730999952810337514498495082193694864072052330039727823295834950475528408806503734532633807489829669776657070348334826671301957532647223951567885683369978350834526756580914371202395312420811025588858709513437627406879555174786349935992115717153517840713345364918512251369963187511581448534228978491177370844217971765032164674649952944114449951790241288237972695337415539510822250364358407975539047415691337015951736312048507836359433740793405627622221397398603329579458204653237298594030685044496090127924446696694676665891446338247353689383674491291597205142671036861383492982348883408420906259168900931235741614977099915942858269341167869161954324631838484125012870971479259329232882281340544839198407105179687413470112862976356598337065757215293740663463060 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p52_0_0,cap_Hlawka330_advB1Span2Cap64p52_0_1,cap_Hlawka330_advB1Span2Cap64p52_2_2,cap_Hlawka330_advB1Span2Cap64p52_0_2,cap_Hlawka330_advB1Span2Cap64p52_0_3,cap_Hlawka330_advB1Span2Cap64p52_0_6,cap_Hlawka330_advB1Span2Cap64p52_0_4,cap_Hlawka330_advB1Span2Cap64p52_0_5,cap_Hlawka330_advB1Span2Cap64p52_2_8,cap_Hlawka330_advB1Span2Cap64p52_2_9]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p52_2_0 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 251482472004104502832963235368929883001233625722436662155683666288836359686014272386528506626783247474855363444087077023055224848516002630487748238450961475935639277845565416094116609360197239621679180630727679618157542040881340029552748124582144 (-2130701481498647565627/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_1 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 2360619222015649161244483577306654621638825796947495632868728172147552145384872150264133865923187562797405210348594661695642374834120469709960742799446870442730261630682675728313788637601840940777520517709053551333356039281855091318372948500787330 (-1062827961805949020233/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_2 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 553996976841928954649020971245510687926071440252806173278603631700748603081029950660573037575615396648449059600538650407529607661203351495382837026822395062097481198808360482188606434237178445486819522475066061659832111934136026194436968059068546 (-133443282624740906043/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_3 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 2316521089971740036199478702150858690865515473101010088815123846068332954515152221954491203119259991136484086879660596670745329523236835584402601812838101507692236872920438996575901563188293344864138235936838786495489677298519195313660356365308032 (-1040781540819431823/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_4 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1293504678314702988667240487086090651702280093013711856732456225015570701191478061503521742386937503778626141089534577868930032011920526572955325740269182537879542580538619776658049443987454681635845766152961537680901931234362811047043262770921730 (-105623412457211730261/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_5 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 952245831896217831402973042000675248974217793512304620028084559969847981023374883349097533746109277200200303589581933690616622069575901338271295688423338125686160330399586240666665463225017485326317981811437500542331140823849881650740075952873730 (-2140759181480059707147/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_6 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1102636672213223679423841343541763817025669602012115343671301747933612581055669966887267938613325198975309087131329676390164755885431880716178640339093196365972543423346651215204728248434363184133911741176738315214560995053363597342886483349672194 (-423361089775051079709/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_7 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1814858702345064972350752142939472966000340548212694838811892430590772122847740208459717616765089810592617003200609148854447878183011245932388313101076673109820701686177900130083107796261879387732038808528844898157667551151926022121523538531930242 (-84408640980180208791/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_8 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 2253568209429332929017740111848977956395655935526777323109966497722100188314840866848297652324884118715033347622289908465530804362882137738827900717086470317795171906089437823287944924344426863622569253660355042973578733592488423764939129647042690 (-530967300654729618111/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_9 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 3699182772719574800981280268940132809417772188972417799251776471431699821776315695981281595354216725331126826434423267369112886483565706261419882644909248455812270237398209207331610898521248851384682081430648127391483891026992858083814685032104066 (-26628733593908776251/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_10 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 3088260175974789909615430095776559110974365693814658113294704430684678117155672326489660169277816467135320731085621295286454859479885058322214856706335533357786249100952045457187616205768293370279168185797316255798593214759970122234230706122948738 (-1075313144654019147/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_11 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 274233554920571108953425278027180054665446373269641516865036974675920862412111870764496768302108697125058499282123533938505761301046073948274316575056156532719204979197330767336297027109237271848788188502462993890863870149884316283758179850412288 (-2103831753073117004271/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_12 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1327157834594271087220604274338191215604192373197270975546947545812476324454587141796015592688690329764499303438783287985890641549499453123783192072290488752066965588357748271992510051354437716130563183044052088557192891540432479175071693857837186 (-2087714755924793754699/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_13 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 446660203371459999018927995605681984465525327486736253000035300195591767711515879585690934215404384584545761730474157318005277980512865388430621252945109442053290319632580478406390792375910494251317752131671055421537413160055945725340307379962114 (-535080770534839705587/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_14 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1575566455413962430890754194515228234378650251481500160244003865768472802869199506326172106659147031012400201614058537903778577773771856139942419717676134661621773614404684420790217185072057987440954965292185376816056814108504268779645875285131525 (-207262586732201517/48828125000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_15 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1269064582133001426027332490824978298069368413459203055677339165925232919403384860637284836768397627090625593088454714521906612193451505209637816047900544891619083562499793984640229024261697039219912571105334327360868776958743592795849656177598720 (-426260618530928047251/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_16 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1080966094151128859543478005453898068415962726641609187600380281959203166909920288375902425836944514058396901884722800745776241933604794054066772603343939614382301805851008993638164542777897320549114352228993604061801698036821226792060811626197248 (-2141017420225267114983/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_17 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 453792842966267849636271086322040769797241333765503255103121362764981250770786907873813584965190995254420225473204772679548562915651587387518451849123085247651874597928770054104536247840206240091911329152264320863277003484795916770485945108738305 (-42691616094251341083/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_18 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 325849534627444303405602574794944609507590786856425928882035161029988765377004411102089043014951086075849829871913658031476249396444207794430590456285182765395019149325402298968607726365889341183410112137414721179119558260084820827812262690812161 (-2138277459517392766029/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_19 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 2131307742437862971064309963345136524181625169811600815040404295811788442608262493056194431414207309670449287220045501421777608048554161299144780340961821225923134926339536759051738394485198088496069792746599189700388272990780346702869354872193154 (-266937847600899359637/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_20 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 928246658168890700620810411372507581796559133993723212968186573536138064656421929139231606568219196146757303716750528706311739066973670056254264244193146212244359467260800250744792674359847736455601679011352151199704489841675366693402967682949380 (-2150386174029430480947/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_21 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1173679495219390448286857067134850225557191118785607567131407562353167733891829697367374274918035730640308644846443844940635779741465994053424047177562080380473474693073169310104558580749247342721361072542043914415396014551693645624148978888605952 (-533149112020649061/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_22 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 966748346536829423541926349910821213079540099502026383817509915510142400262252818800223893507571752570885701118889799715493273676889384933341988000190261353703145756851613047137931659891436806847426121196461619414307165519180823468161155567243395 (-414201085364813913/97656250000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_23 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1161131203699308881735564980212127274154738409914597797239580431801444396658913713975281725882431150470130831223300722086515412444902759386362202426145860381263720417820539455339700446820969954241457150846545337489640172020693942423532561535570049 (-10596940773227163/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_24 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1502757910929651601154055141593544646290475046251943134912939695025115239427537279875354574666660270516029961074605495786595323559453235202014610635445135815703571683784315731504774568652769191247224001634649715616562656947735350173225796620218628 (-1072167308781922077/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_25 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 588842743968521381592651379365686293969055618548964727519066939720630183878048377947809936481518257927682488065907571320584356334828207751989199653083226905179794627065314671994407199190503687169946554644639023766967195772028852718370399630356736 (-2137313833536530586921/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_26 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 501895716756543536942406834345727705726440531054999227329434449187637541292868987521362512539862029578917608159939411525138200926770239832654859346353488075914895016800957952389831454081637433105621632508465844910961764112995524967589581219537152 (-42904204375308651261/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_27 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 665715677672055532235187530985856295004173366644678918044973258562369264637120900166441992367695762030974832569150912088591644550113530269205388152139395800211398351345386306304902393207541044190353122358054461798084752694858237108810827429630209 (-33608304188563961133/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_28 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 578054860352583003509177538003698778133510894348782446911021841751452526238289163208327653364315355245012657605868073178735036198865730795439497521697169540474592658589299607540901736547968041139476586085491810024832652614392988405262653653885058 (-10706946315061639971/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_29 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1445342607998300318798653175986418868002145206390455154194533734972286335807330830122529439426550271553776665438745547900504714140691288318771161360383416416667269246209155944451912615785018391565969365718256530098421354810696186901441809974092036 (-1073663509064263995927/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_30 : ReplayLeaf 139 10 := (decodeReplayLeaf 15 64726469487644201753003301442522997221481507915675186654562802803605617694776894703488375603109648955167716983873573685368508713445528561370374382225369844043289852677256858827631862485250610529394819613888306046194978835266486400 (-1069170310627669918551/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_31 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1260643010138930802810964026001723062467672195583346257707807350630340563513517522929811982809785833570751089057961144694766705112083820335400007367835749741158748066393585004755566655824717269295638214348686668245730032704635537267413363088253057 (-1060203841121550579/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_32 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 965838214660603880564699855875629241762136740244675080120202141234248173763598335788179259699448369169261012026791283686499077720008898648847039128018933168101339427675048657441679092616815781038911855577740227297233897319666294041629116151419011 (-1060826567368793169/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_2_33 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 1147433044346594984511102498717342792003747982984547074411014381800759417527685621084835900019042524298658638046644710630028239114249845354149133073321892840139146227020485458979029034667128930855340550528047501459219899685242169499761814080733444 (-2148094978784131192299/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p52_2 : ChartTree 139 10 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_1))
        (.split 2 false
          (.split 2 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_2)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_3))
            (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_4))
          (.split 2 true
            (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_5)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_6))))
      (.split 2 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_7)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_8))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_9)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_10))))
    (.split 1 false
      (.split 0 true
        (.split 2 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_11)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_12))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_13))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_14))
      (.split 2 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_15)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_16))
              (.split 1 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_17)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_18)))
            (.split 0 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_19)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_20)))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_21)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_22))
            (.split 0 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_23)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_24))))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_25)
                (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_26))
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_27))
            (.split 0 false
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_28)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_29)))
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_30)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_31))
            (.split 0 true
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_32)
              (.leaf leaf_Hlawka330_advB1Span2Cap64p52_2_33))))))

private def supportIndex_Hlawka330_advB1Span2Cap64p52_2 {n : ℕ} (start : ℕ) (h : start+n≤139)
    (j : Fin n) : Fin 139 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB1Span2Cap64p52_2_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB1Span2Cap64p52_2.support (supportIndex_Hlawka330_advB1Span2Cap64p52_2 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p52_2_through128 : ∀ j : Fin 64, ((model_Hlawka330_advB1Span2Cap64p52_2.support (supportIndex_Hlawka330_advB1Span2Cap64p52_2 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p52_2_through139 : ∀ j : Fin 11, ((model_Hlawka330_advB1Span2Cap64p52_2.support (supportIndex_Hlawka330_advB1Span2Cap64p52_2 128 (by decide) j)).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB1Span2Cap64p52_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p52_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p52_2 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p52_2_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p52_2 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p52_2_through128 a
    rwa [hEq] at hValid
  by_cases ht139 : j.val<139
  · let a : Fin 11 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_Hlawka330_advB1Span2Cap64p52_2 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_Hlawka330_advB1Span2Cap64p52_2_through139 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_0.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_1_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_1.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_2_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_2.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_3_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_3.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_4_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_4.Valid model_Hlawka330_advB1Span2Cap64p52_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p52_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_5_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_5.Valid model_Hlawka330_advB1Span2Cap64p52_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p52_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_6_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_6.Valid model_Hlawka330_advB1Span2Cap64p52_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p52_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_7_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_7.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p52_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_8_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_8.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_9_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_9.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB1Span2Cap64p52_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_10_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_10.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p52_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_11_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_11.Valid model_Hlawka330_advB1Span2Cap64p52_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_12_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_12.Valid model_Hlawka330_advB1Span2Cap64p52_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_13_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_13.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_14_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_14.Valid model_Hlawka330_advB1Span2Cap64p52_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p52_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_15_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_15.Valid model_Hlawka330_advB1Span2Cap64p52_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p52_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_16_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_16.Valid model_Hlawka330_advB1Span2Cap64p52_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_17_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_17.Valid model_Hlawka330_advB1Span2Cap64p52_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p52_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_18_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_18.Valid model_Hlawka330_advB1Span2Cap64p52_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_19_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_19.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_2_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_20_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_20.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_21_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_21.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_2_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_22_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_22.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_23_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_23.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_2_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_24_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_24.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_25_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_25.Valid model_Hlawka330_advB1Span2Cap64p52_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p52_2_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_26_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_26.Valid model_Hlawka330_advB1Span2Cap64p52_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_26 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_27_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_27.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_27 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_28_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_28.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_2_28 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_29_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_29.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_2_29 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_30_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_30.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p52_2_30 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_31_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_31.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p52_2_31 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_32_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_32.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB1Span2Cap64p52_2_32 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_2_33_valid : leaf_Hlawka330_advB1Span2Cap64p52_2_33.Valid model_Hlawka330_advB1Span2Cap64p52_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p52_2_33 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p52_2 : tree_Hlawka330_advB1Span2Cap64p52_2.Valid model_Hlawka330_advB1Span2Cap64p52_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_2_0_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_1_valid⟩,⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_2_2_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p52_2_4_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p52_2_5_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_6_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_2_7_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_8_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p52_2_9_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_10_valid⟩⟩⟩,⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_2_11_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_12_valid⟩,leaf_Hlawka330_advB1Span2Cap64p52_2_13_valid⟩,leaf_Hlawka330_advB1Span2Cap64p52_2_14_valid⟩,⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_2_15_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_16_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p52_2_17_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_18_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p52_2_19_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_20_valid⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_2_21_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_22_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p52_2_23_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_24_valid⟩⟩⟩,⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_2_25_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_26_valid⟩,leaf_Hlawka330_advB1Span2Cap64p52_2_27_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p52_2_28_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_29_valid⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_2_30_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_31_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p52_2_32_valid,leaf_Hlawka330_advB1Span2Cap64p52_2_33_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p52_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p52_2.orders model_Hlawka330_advB1Span2Cap64p52_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p52_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p52_2.orders model_Hlawka330_advB1Span2Cap64p52_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p52_2.orders model_Hlawka330_advB1Span2Cap64p52_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p52_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_2_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_6_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_2_8_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_2_9_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p52_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p52_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p52_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p52_2.signs i (model_Hlawka330_advB1Span2Cap64p52_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p52_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p52_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p52_2 valid_Hlawka330_advB1Span2Cap64p52_2
private def model_Hlawka330_advB1Span2Cap64p52_3 : ChartReplay 128 37 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 3425708829857569301367351677068653736973665254151200307775672880361957232929569452264096550714789422486174995496295441726509461222496385640404715619399426813317307084716726053294679887092772097535192433748491111089058609399747619790287645578427298401865034768736454998727925391572340037096313064580913298411772773642799480641642937189470211731080990197654541801463243182286786963667952139155952400900577470630973792175103162896140520412574214927998845117687751060251602090855032934969469999576436841481799382750355857974590123629367978251822001336947064470503007506968115095886642256561666051923600934061170309577211203376386520165658171633388840300944112611340428751935343627666665438036877892363147777921198578413724491189615018366944460000886520384267023248295883691957079090578272895855072354198770798030141616155377431266923716669829397371155563603963844285583699297538990627294987749541754358959197754208578635253346257346627722412261756879692001605509 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p52_0_0,cap_Hlawka330_advB1Span2Cap64p52_1_2,cap_Hlawka330_advB1Span2Cap64p52_0_1,cap_Hlawka330_advB1Span2Cap64p52_0_2,cap_Hlawka330_advB1Span2Cap64p52_2_2,cap_Hlawka330_advB1Span2Cap64p52_0_3,cap_Hlawka330_advB1Span2Cap64p52_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p52_3_0 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 361331133395916026739901137416051613767293102512622354603265610007091799825395153872399026673347418358034139167742952469986353550384250072211155600833650415916076965461201210420427681364033631384493838438068418580812767664945433140267467088748800 (-42450638207456930697/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_3_1 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3576347970891210004957082568274864996130802559435337114788642514141781828562791173850259380454682323911567318838067486457337474754128818283579184806617880446755018761209394278210958766084065633979821353038299464583036315259790341103492098508845184 (-2059560137707268971371/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_3_2 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 676985716034740656393476532981326578271143652886854260869446923827934702687651840923485283581027883926717674911365880604991913240319997541161990295672612127699073071371119894847742735469926107232797591531808929982154928203566732108690345151611010 (-533616233119750919871/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_3_3 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 992023976183287860805368871281382218459783009729482624678566233642176766998651949694096411459869502692039736360014917073365821091282915902736461186451079257297603249896794612505646501207440242293061997461042192785361408220217104368207838601973890 (-2149551816598399548189/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_3_4 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 658744867661901515707091628314797609582162147940440658855729785741294054216364660457017644754938330307430881970161606347097741183898676273087137326742467289404041997809507656054276301317355587420137630553201218684600502309395389158453499697950850 (-214522439370978564867/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_3_5 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 803740008003069329003613505155664305367265260198664903476524649981257000372913398283151619128064169280185992062176778809938835026846709972658280907278148415183833616570496956874804421402381561788701154397661972443529550485976390075750118197375106 (-166694385512133027/39062500000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_3_6 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2142897611070943626082485182552943882994981822590033557840648079702260684832750230115390576754295572349936958441734321879305013479820618024193682567459909375263127029857739379791497324823251917053348701566173753025702798734188885205654560415158402 (-257714617198852904769/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p52_3_7 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2034956679027151394175417331794858000079185488311302915319634709041934261305051877341346464513790946885541157360413241409800066237803885885070019843787624554800051833109590935400687890108663816087472066093104882914486663992487907246561126686408834 (-2149652175122504560821/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p52_3 : ChartTree 37 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_3_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_3_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p52_3_2))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB1Span2Cap64p52_3_3)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p52_3_4)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p52_3_5))
          (.leaf leaf_Hlawka330_advB1Span2Cap64p52_3_6))))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p52_3_7)

private theorem support_Hlawka330_advB1Span2Cap64p52_3 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p52_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p52_3_0_valid : leaf_Hlawka330_advB1Span2Cap64p52_3_0.Valid model_Hlawka330_advB1Span2Cap64p52_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_3_1_valid : leaf_Hlawka330_advB1Span2Cap64p52_3_1.Valid model_Hlawka330_advB1Span2Cap64p52_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_3_2_valid : leaf_Hlawka330_advB1Span2Cap64p52_3_2.Valid model_Hlawka330_advB1Span2Cap64p52_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p52_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_3_3_valid : leaf_Hlawka330_advB1Span2Cap64p52_3_3.Valid model_Hlawka330_advB1Span2Cap64p52_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB1Span2Cap64p52_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_3_4_valid : leaf_Hlawka330_advB1Span2Cap64p52_3_4.Valid model_Hlawka330_advB1Span2Cap64p52_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p52_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_3_5_valid : leaf_Hlawka330_advB1Span2Cap64p52_3_5.Valid model_Hlawka330_advB1Span2Cap64p52_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p52_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_3_6_valid : leaf_Hlawka330_advB1Span2Cap64p52_3_6.Valid model_Hlawka330_advB1Span2Cap64p52_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p52_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p52_3_7_valid : leaf_Hlawka330_advB1Span2Cap64p52_3_7.Valid model_Hlawka330_advB1Span2Cap64p52_3 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p52_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p52_3_7 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p52_3 : tree_Hlawka330_advB1Span2Cap64p52_3.Valid model_Hlawka330_advB1Span2Cap64p52_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_3_0_valid,leaf_Hlawka330_advB1Span2Cap64p52_3_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p52_3_2_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p52_3_3_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p52_3_4_valid,leaf_Hlawka330_advB1Span2Cap64p52_3_5_valid⟩,leaf_Hlawka330_advB1Span2Cap64p52_3_6_valid⟩⟩⟩,leaf_Hlawka330_advB1Span2Cap64p52_3_7_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p52_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p52_3.orders model_Hlawka330_advB1Span2Cap64p52_3.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p52_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p52_3.orders model_Hlawka330_advB1Span2Cap64p52_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p52_3.orders model_Hlawka330_advB1Span2Cap64p52_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p52_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_1_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_2_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p52_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p52_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p52_3.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p52_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p52_3.signs i (model_Hlawka330_advB1Span2Cap64p52_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p52_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p52_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p52_3 valid_Hlawka330_advB1Span2Cap64p52_3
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
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p52_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p52_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p52_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p52_3 p ha hb X h

#print axioms solution
