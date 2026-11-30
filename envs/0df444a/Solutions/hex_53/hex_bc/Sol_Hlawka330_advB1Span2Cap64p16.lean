-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:18:38.989903+00:00
-- url     : https://prove2.me/submissions/ff7f4573-f648-44a4-9aaf-e9068b5fd096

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
private def cap_Hlawka330_advB1Span2Cap64p16_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p16_0_0_valid : cap_Hlawka330_advB1Span2Cap64p16_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p16_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p16_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p16_0_1_valid : cap_Hlawka330_advB1Span2Cap64p16_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p16_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p16_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p16_0_2_valid : cap_Hlawka330_advB1Span2Cap64p16_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p16_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p16_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p16_0_3_valid : cap_Hlawka330_advB1Span2Cap64p16_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p16_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p16_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p16_0_4_valid : cap_Hlawka330_advB1Span2Cap64p16_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p16_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p16_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p16_0_5_valid : cap_Hlawka330_advB1Span2Cap64p16_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p16_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p16_0 : ChartReplay 128 49 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 50202564467437724879990160589525423029135144936203571888968889443732679313476296108097561704341164131603071029870739028155445315550084721620382151143474631183841495526696369213134725091249492343471764982355747789317241316099751587685134386928059947011512498849295850561649768878599059504586001620569934950693883288360907669732730697187726665755924003872156149118860525690744689630623507503342191774117274571172585275378127873851448278970737654264751466742637343013537535734574971981790710407862691585866690259963853128659373183921597668220494584816080558146289084836109278556773067408425606429992343335684447976098756048255365535729575831636045628828607523184183207878913384524084392895656522218864576981608159748038445109327045351387007161538543216914865740163691869681327417628192947847182852018812461159593463687647324603276871661126481825778376840533408128799090169755258418366965888438053311993854775695523495717157520487694051745724472506861774187443355406352624025650137764482222142866958515207182890472470828147311197161013854840571132655984970498558134639195101789129192881263952571827798172853127850369967841703439070655050964528703534004822493564582851384765292413413777552045065215916094342306045959107284338917715591565912633968910332565108025845485079381 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p16_0_0,cap_Hlawka330_advB1Span2Cap64p16_0_1,cap_Hlawka330_advB1Span2Cap64p16_0_2,cap_Hlawka330_advB1Span2Cap64p16_0_3,cap_Hlawka330_advB1Span2Cap64p16_0_4,cap_Hlawka330_advB1Span2Cap64p16_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p16_0_0 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 405274286198123893282007083687017302474495440135499767741163987316034068372016981933570888956305270140794499164596041619649891008830237876401150880662036832874676653696401174118719228184421446514180364129183652030946937517208454216284046791422208 (-106074817731621454713/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_0_1 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 1399898995667105947784764196485134929302491169812247455605024363033350864727353787357862266825157753270300689054909210875670973332554444366113477327462561287195938587259425502692547400077986794323274351915569417567683746080647032751313978543001730 (-2118000802793996246967/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_0_2 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 373154825331980701684986767827500366404333227419777011173851836082136308197320364803610986919818432434965097329192491105106274707179062993790452566803501678521559058277573807026501788440335147000349667401408904751580458545194968053230285667926272 (-428414919544168095333/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_0_3 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 297386698269795016553332739933327692738940355780411103138835893881844711019031783937931383955048766248227639489069070166596473648926972388745383891413086836813061513099564351451965434206288749645676601723913404933656724816644968510206619991871746 (-2112803375557347593553/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_0_4 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 3567168693663340814385949230677802575812016851807916630454666132874437533539855809515834673493084005429775139930396150770463113810763067957301211610521572838763982777034521780081650204086126153955253272045814921035860225471844515858143187959738498 (-1027136963439843819/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_0_5 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 2087108965051107042845594565200922213046840535709724758318250601794234284937187288441679631684066239780796480745698355864866534025377713397605675093139313582798870180106060099145854480233610738771431846317816951950882712783657822391449856822648962 (-10760359949713626909/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_0_6 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 2908553358109765045021358505410611963336863171773583077096722523164095713608068631605491578010373383907711460173865747902433793906471805574589659637316450101963924122289731947787512119098282278455575974560070026301092181220518617038115544335028354 (-2075263585684281955947/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_0_7 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 1412881515580197369096510799506757021963628000540305535547287923534966926350567694432962483824116310489935116500662144165926594050737214748845999380374486976142590250267542609971438258138792191543641421021369549028086961585955582629432202342543490 (-269001350658337378017/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_0_8 : ReplayLeaf 49 6 := (decodeReplayLeaf 16 3424368971027267239047178671539908389658772563950718365300618980170960854161952859631455071282442983750512557394998037839906267982065417238974636212465156478867368864458874827362797931416675222608635063652703172414978030847247975534757726222119042 (-19720378884618651/5000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p16_0 : ChartTree 49 6 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p16_0_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p16_0_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p16_0_2)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p16_0_3)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p16_0_4)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p16_0_5)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p16_0_6)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p16_0_7))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p16_0_8))

private theorem support_Hlawka330_advB1Span2Cap64p16_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p16_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p16_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p16_0_0.Valid model_Hlawka330_advB1Span2Cap64p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p16_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p16_0_1.Valid model_Hlawka330_advB1Span2Cap64p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p16_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p16_0_2.Valid model_Hlawka330_advB1Span2Cap64p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p16_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p16_0_3.Valid model_Hlawka330_advB1Span2Cap64p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p16_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p16_0_4.Valid model_Hlawka330_advB1Span2Cap64p16_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p16_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p16_0_5.Valid model_Hlawka330_advB1Span2Cap64p16_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p16_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p16_0_6.Valid model_Hlawka330_advB1Span2Cap64p16_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p16_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p16_0_7.Valid model_Hlawka330_advB1Span2Cap64p16_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p16_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_0_8_valid : leaf_Hlawka330_advB1Span2Cap64p16_0_8.Valid model_Hlawka330_advB1Span2Cap64p16_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p16_0_8 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p16_0 : tree_Hlawka330_advB1Span2Cap64p16_0.Valid model_Hlawka330_advB1Span2Cap64p16_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p16_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p16_0_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p16_0_2_valid,leaf_Hlawka330_advB1Span2Cap64p16_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p16_0_4_valid,leaf_Hlawka330_advB1Span2Cap64p16_0_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p16_0_6_valid,leaf_Hlawka330_advB1Span2Cap64p16_0_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p16_0_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p16_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p16_0.orders model_Hlawka330_advB1Span2Cap64p16_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p16_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p16_0.orders model_Hlawka330_advB1Span2Cap64p16_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p16_0.orders model_Hlawka330_advB1Span2Cap64p16_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p16_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p16_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p16_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p16_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p16_0.signs i (model_Hlawka330_advB1Span2Cap64p16_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p16_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p16_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p16_0 valid_Hlawka330_advB1Span2Cap64p16_0
private def model_Hlawka330_advB1Span2Cap64p16_1 : ChartReplay 128 40 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1987500853800170843691689103775822161566069444566412483175314137961595839573196886566525330755259703354094806771691584245159218171935876759494191398797015215239595390218765380074662453989060160149917195990588531808147729333653372192549909708747410499563191366610489676740413420962960313835556204924860326554730317076094102214897638394947576903370751823828181498246989463873945788497259675400424284291014389794870559680378645878323370680607598709782103529353580981029338772945046265163834274232383882592781891898191302805702887882160276436975492531016938987174783655829460996539744885163232257427203840990196366846398455677205789227611775060832720315859200752577626840728367677089498916756941625704656856267614374825145286208246247755616794691991719799800485383085982984841632330929300175211145160815765014801742163900934837419925046602203162083803970660427871351260595642571301825120516651801736618916957378526595933995199986892501981818804618401635538229391780890464082381820623172876224069424030686982213534232211603414609088646034301 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p16_0_0,cap_Hlawka330_advB1Span2Cap64p16_0_2,cap_Hlawka330_advB1Span2Cap64p16_0_3,cap_Hlawka330_advB1Span2Cap64p16_0_4,cap_Hlawka330_advB1Span2Cap64p16_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p16_1_0 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 419202518095703723966525245266529836446096073061549829396206446147150541328421266091789520830194878973259317045709073109438766706213532897558451841766516292064232952737944900104353181932466623479623025225155648161675054481148643133128360640581888 (-2123080381734125369559/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_1_1 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 1521587003200740991180668430836552848504062163540092911457103948771987327524441271381426020401228543298516071307252191723815430582283805820266076043247743584148928124080838035937966383210530306993507580811054399587400537192473864240707570717335682 (-1058888471384415362427/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_1_2 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 899304896883985567623028546966496595149473016448086922226210665093692730300591806241009543246301915101132509744681572352003402743303664021780951732477019685703813939542753169446077897240061133198123773712171261849139775269864904382382649379389697 (-134394801533012491977/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_1_3 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 352828425210602114914347531571523892537024875789020451933632622371137478951996650904798901360510131625855181402208289824386440763453538993897494955741475071183790490674687324444432439876384229777867945368141988173638053175904210194359622674800770 (-1062133305775529059689/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_1_4 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 3724410970903993700179769587353364443530772224751726332105342751756197336986211893224783278685062589503624562443933936546177920382631785886354632461854056828018940951863959364187849694827203362134320097552633363152875653056103199077182194222223490 (-13405169789312427/3125000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_1_5 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 2107973807337940914586105200908744501311143385561577430372810887226370829443023991617733140268197169710400050669714742400224968586139623147961469226010048452453905811884239905961390160813289570799074872037510369696160034562184323832577376235565185 (-2102338782506629896177/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_1_6 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 1411834819642755004293584060564811325471846757237033003077264913957569929640154990377717156306110549615487388581735452343103124572181935345667338139005108028363952071365215035244122020371806099797700106559557425804604586002947221964523419433496836 (-2149792815958838181441/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_1_7 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 3073209816226495739782540118096191799508921329176124128378827166598212493755667563715282484169023141145261249972351444610121730750115417294154054037393781533711512797359837957928389045931555133670969569759003689072839519995453508655390550256914561 (-510860416152674378913/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_1_8 : ReplayLeaf 40 5 := (decodeReplayLeaf 16 3267103485970756202122718450449770354338461924510557655369715681374542365572005435949634962230260446306843467712042624807110118190756806029981296900928104417104603381755661658256478668690723869182574101653938026747673934158478664172375005311426690 (-940735640238675657/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p16_1 : ChartTree 40 5 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p16_1_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p16_1_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p16_1_2)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p16_1_3)))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p16_1_4))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p16_1_5)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p16_1_6)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p16_1_7)))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p16_1_8))

private theorem support_Hlawka330_advB1Span2Cap64p16_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p16_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p16_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p16_1_0.Valid model_Hlawka330_advB1Span2Cap64p16_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p16_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p16_1_1.Valid model_Hlawka330_advB1Span2Cap64p16_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p16_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p16_1_2.Valid model_Hlawka330_advB1Span2Cap64p16_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p16_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p16_1_3.Valid model_Hlawka330_advB1Span2Cap64p16_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p16_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_1_4_valid : leaf_Hlawka330_advB1Span2Cap64p16_1_4.Valid model_Hlawka330_advB1Span2Cap64p16_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p16_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_1_5_valid : leaf_Hlawka330_advB1Span2Cap64p16_1_5.Valid model_Hlawka330_advB1Span2Cap64p16_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p16_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_1_6_valid : leaf_Hlawka330_advB1Span2Cap64p16_1_6.Valid model_Hlawka330_advB1Span2Cap64p16_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p16_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_1_7_valid : leaf_Hlawka330_advB1Span2Cap64p16_1_7.Valid model_Hlawka330_advB1Span2Cap64p16_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p16_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_1_8_valid : leaf_Hlawka330_advB1Span2Cap64p16_1_8.Valid model_Hlawka330_advB1Span2Cap64p16_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p16_1_8 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p16_1 : tree_Hlawka330_advB1Span2Cap64p16_1.Valid model_Hlawka330_advB1Span2Cap64p16_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p16_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p16_1_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p16_1_2_valid,leaf_Hlawka330_advB1Span2Cap64p16_1_3_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p16_1_4_valid⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p16_1_5_valid,⟨leaf_Hlawka330_advB1Span2Cap64p16_1_6_valid,leaf_Hlawka330_advB1Span2Cap64p16_1_7_valid⟩⟩,leaf_Hlawka330_advB1Span2Cap64p16_1_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p16_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p16_1.orders model_Hlawka330_advB1Span2Cap64p16_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p16_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p16_1.orders model_Hlawka330_advB1Span2Cap64p16_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p16_1.orders model_Hlawka330_advB1Span2Cap64p16_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p16_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_5_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p16_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p16_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p16_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p16_1.signs i (model_Hlawka330_advB1Span2Cap64p16_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p16_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p16_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p16_1 valid_Hlawka330_advB1Span2Cap64p16_1
private def cap_Hlawka330_advB1Span2Cap64p16_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p16_2_3_valid : cap_Hlawka330_advB1Span2Cap64p16_2_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p16_2_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p16_2 : ChartReplay 128 19 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 124479815739990332718138859370935197790750627358180653516827439916108332025443175567026902887466734462167001853134002518847420071511954659682278386301536156735392562748344806777799974089115513164764636696140428980791765696016790966778103506952530057085260104320576218265210897204577173619375994330480329361985864536622409242991380045034666654810722051035868709162395906332792436967693715097709345945772106866297017264582271893991140395371782886191538599032628667773708911997071784142732136477 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p16_0_0,cap_Hlawka330_advB1Span2Cap64p16_0_1,cap_Hlawka330_advB1Span2Cap64p16_0_2,cap_Hlawka330_advB1Span2Cap64p16_2_3,cap_Hlawka330_advB1Span2Cap64p16_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p16_2_0 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 120687415383313705781562750101083580923660456644264432017931897975507203177817234774445490965645691870629485042163090630052920184774505724568843114421832657167178019171177377033529786816960395838512602464996639957893413655180869983220439976509696 (-2097192274684675518921/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_2_1 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 938140038067431013882958396406900243478396993556263257933182622597123559227639255913041716179309047637295632537151059355644128745053733668288412463922553316304264996250492102782864682204745437741655433387429136128053359235322929780794132821209218 (-4150815619808403/1000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_2_2 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 1003127444419807611324399928803193333097614461244507897178477266541533297100681748455525319861451823102215952903041383810769107992262968065133729225996102378339731324374752397088422882322993919722003612030002284109341041614267070003301968969347331 (-2124553994328579029523/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_2_3 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2896896080018276896436347082422632622183454766259368235137462359955505419660581048360351247596530466405347081529503722224747672756523293167735972248252438239125553852353133750414401165767511219952709880869933184352551587305895766362768594982584450 (-2083828164728795865927/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p16_2_4 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 3502948239205402250248180771297616487839841492427218713547313508149575105351961966207786356150813019243771919243408553957710389631761718485532128329501672095105411567478910495741917738686330059038951533050675956519072309883371058887189365532774530 (-1051576927325667344331/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p16_2 : ChartTree 19 5 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p16_2_0)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p16_2_1))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p16_2_2))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p16_2_3))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p16_2_4)

private theorem support_Hlawka330_advB1Span2Cap64p16_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p16_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p16_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p16_2_0.Valid model_Hlawka330_advB1Span2Cap64p16_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p16_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_2_1_valid : leaf_Hlawka330_advB1Span2Cap64p16_2_1.Valid model_Hlawka330_advB1Span2Cap64p16_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p16_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_2_2_valid : leaf_Hlawka330_advB1Span2Cap64p16_2_2.Valid model_Hlawka330_advB1Span2Cap64p16_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p16_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_2_3_valid : leaf_Hlawka330_advB1Span2Cap64p16_2_3.Valid model_Hlawka330_advB1Span2Cap64p16_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB1Span2Cap64p16_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p16_2_4_valid : leaf_Hlawka330_advB1Span2Cap64p16_2_4.Valid model_Hlawka330_advB1Span2Cap64p16_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p16_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p16_2_4 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p16_2 : tree_Hlawka330_advB1Span2Cap64p16_2.Valid model_Hlawka330_advB1Span2Cap64p16_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p16_2_0_valid,leaf_Hlawka330_advB1Span2Cap64p16_2_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p16_2_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p16_2_3_valid⟩,leaf_Hlawka330_advB1Span2Cap64p16_2_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p16_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p16_2.orders model_Hlawka330_advB1Span2Cap64p16_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p16_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p16_2.orders model_Hlawka330_advB1Span2Cap64p16_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p16_2.orders model_Hlawka330_advB1Span2Cap64p16_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p16_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_2_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p16_0_3_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p16_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p16_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p16_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p16_2.signs i (model_Hlawka330_advB1Span2Cap64p16_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p16_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p16_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p16_2 valid_Hlawka330_advB1Span2Cap64p16_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p16_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p16_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p16_2 p ha hb X h

#print axioms solution
