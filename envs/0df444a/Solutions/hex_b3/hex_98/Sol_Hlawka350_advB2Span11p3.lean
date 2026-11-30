-- Prove2me | solution 1 for Hlawka350.advB2Span11p3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:34:40.441532+00:00
-- url     : https://prove2.me/submissions/f330dd7c-5516-45fc-83f1-648e4000cff3

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB2Span11N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10215844689665, 10215844689668), (10432946153773, 10432946153776), (10651292501080, 10651292501083),
  (10870872129182, 10870872129185), (11091673713336, 11091673713339), (11313686195878, 11313686195881), (11536898776187, 11536898776190),
  (11761300901166, 11761300901169), (11986882256197, 11986882256200), (12213632756554, 12213632756557), (12441542539229, 12441542539232),
  (12670601955163, 12670601955166), (12900801561840, 12900801561843), (13132132116235, 13132132116238), (13364584568090, 13364584568093),
  (13598150053498, 13598150053501), (13832819888778, 13832819888781), (14068585564628, 14068585564631), (14305438740529, 14305438740532),
  (14543371239404, 14543371239407), (14782375042504, 14782375042507), (15022442284503, 15022442284506), (15263565248820, 15263565248823),
  (15505736363116, 15505736363119), (15748948194989, 15748948194992), (15993193447842, 15993193447845), (16238464956915, 16238464956918),
  (16484755685478, 16484755685481), (16732058721175, 16732058721178), (16980367272505, 16980367272508), (17229674665448, 17229674665451),
  (17479974340211, 17479974340214), (17731259848104, 17731259848107), (17983524848528, 17983524848531), (18236763106078, 18236763106081),
  (18490968487748, 18490968487751), (18746134960243, 18746134960246), (19002256587386, 19002256587389), (19259327527610, 19259327527613),
  (19517342031552, 19517342031555), (19776294439718, 19776294439721), (20036179180235, 20036179180238), (20296990766683, 20296990766686),
  (20558723795991, 20558723795994), (20821372946413, 20821372946416), (21084932975566, 21084932975569), (21349398718535, 21349398718538),
  (21614765086042, 21614765086045), (21881027062666, 21881027062669), (22148179705132, 22148179705135), (22416218140642, 22416218140645),
  (22685137565273, 22685137565276), (22954933242409, 22954933242412), (23225600501235, 23225600501238), (23497134735272, 23497134735275),
  (23769531400952, 23769531400955), (24042786016248, 24042786016251), (24316894159331, 24316894159334), (24591851467279, 24591851467282),
  (24867653634816, 24867653634819), (25144296413093, 25144296413096), (25421775608499, 25421775608502), (25700087081514, 25700087081517),
  (25979226745585, 25979226745588)
]

def supportGridAdverse375BLowerB2Span11N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB2Span11N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB2Span11N64 : supportGridAdverse375BLowerB2Span11N64.Valid (73/53:ℚ) (73/53:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (18/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (265407583517/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (722648454239/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1515407583517/1250000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1515407583517/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(18/5:ℚ)) ⟨1515407583517, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6784278788307/5000000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6784278788307/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(18/5:ℚ)) ⟨6784278788307, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (18/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32779/25000:ℚ),(50721/25000:ℚ),(368499/500000:ℚ),(265407583517/1250000000000:ℚ),(722648454239/5000000000000:ℚ)⟩
private def cap_adv350B2Span11_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_3_0_valid : cap_adv350B2Span11_3_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_3_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_3_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_3_1_valid : cap_adv350B2Span11_3_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_3_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_3_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_3_2_valid : cap_adv350B2Span11_3_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_3_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_3_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_3_3_valid : cap_adv350B2Span11_3_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_3_3) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_3_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_3_4_valid : cap_adv350B2Span11_3_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_3_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_3_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_3_5_valid : cap_adv350B2Span11_3_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_3_5) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_3_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_3_6_valid : cap_adv350B2Span11_3_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_3_6) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_3_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_3_7_valid : cap_adv350B2Span11_3_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_3_7) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_3 : ChartReplay 64 71 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 42668073689120978006723063513308195627299069259902592917754814405585740207676732262131854196962180172078581549087925283315858716220772959235264080175591302697628312626156818435189711501447222140635645202559957319145395611708776139365847496530195008068369730439523940930293142008189478587541081703275842015087017974751116822243392433457883508453303080557722483679175429489446054992345991623581767063184076520266314240154364725467618740445516395417285835085396118843910610864812171635531642965270590636362882109508462586445497203744015940484776940474858297303994371327069395623489044621127685588164085770202520165582546071824562472097351873883676284868535292869671583276737932637498322685441150485558376635183117999889494115683916722379080488880748965156186719918341423114113891830484153171899099451830698552328850531181059779444858946031635132122198850947034781180309651036397977891774125096999904788471012521921140286089591589346506248984711494842403407540205970983474479264824982261832748922737925411766332132625795818931562523269438485644037363751294496519488627112616331136583346418466919532035485129671487702771457082790219256486410677301467953521392163754803371274980183289736844083759590217235097244217062348901079328740141334631625915389366820653469698039382920447050820816103269416617053219905491994950590363745112994495326366635820961777547802891758417604166725731022128568775651948666771701375685555720947319947262596582158669954375157874457469012047926712586079791613091591818978199538352713658274244744186150505608934128648189845488419880051812074341512442920336070326091251786651277533425613581012448276188681816085377269357905323430676698335570316464670200115235210842837098533658769540924986471766498693120064722948432194704032594320377517368738962968943541851933776062290760424555267013962025649802429819727242061299572392 j.val
  caps := ![cap_adv350B2Span11_3_0,cap_adv350B2Span11_3_1,cap_adv350B2Span11_3_2,cap_adv350B2Span11_3_3,cap_adv350B2Span11_3_4,cap_adv350B2Span11_3_5,cap_adv350B2Span11_3_6,cap_adv350B2Span11_3_7]
  extra := asRow 0 0

private def leaf_adv350B2Span11_3_0 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 1055124647014336343977264734499787364801461896558929055795185360239085074053679339596480693532112964046237959824618759653159795563207361760881356157796519996749272669945693026560440276020443706294225396232369872815909634169728987123378789332701314 (-75284947094752642899/15625000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_1 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 600671515056204993174459701680018051309182571992414704086401144510248774109034646372707946535814445083165311876257266932096542054066993974963905595011028940106250837363793627948245505450493891568000031475115502772908000377176951394191637780115715 (-121203618780995408259/25000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_2 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 1190186685886612705679729664306224541038646747727676786031298057963602848279858905676350957510006936809298001099510386794422940067840436530988392188912210881737177290228743076894985852360756923405489902203201158525228668604141975538208414251352194 (-151010722996305258261/31250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_3 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 891322398012161471256530311492875874166523391914978973557543109462223680670620125070806491798366947343895429745937857770462325182473972915740538421181218483218484951534191825446655982169116629468865681742056694476337363837892700577308524209201411 (-151165539738154560951/31250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_4 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 423961448740132219348887419038768509731008361718515158008687678814566619350365211743000504315751271915581038872826883573719811907683251122865305855862201513796595105030651079164673338630390928001375812464135566072807891275682957178445621669253376 (-2405334750340449876807/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_5 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 532678449104344945794288024536846284892893906928971586462591602906843730044008892558847356600708385815230384285804864873013257651098543973883147265029754459921960934976652742030371113988992413170200014847942502148038555415338867743466213053198595 (-303872901855843216663/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_6 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 2168138936908776259272184782137644519864259491104083465383860065498074818164213347676241659024474031084789520563485026880767704979407852953876926175988068717207355596614414533392698717865983169986812392626209288970801452341442440997575009526272130 (-2408207846662647271893/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_7 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 1263756530081252202152060244743923086769643247362758871372438319584762546767320494145217219830275078217961237145155042317063560275747326365393325632258046568966154112247691945312566440714816244557892002943786082253945407525851075808908639349952771 (-600107942669586979527/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_8 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 1405769479108109724329133569170322518627759821735611028028924636938489153400996750490778381314796951442052585969503240810768019349821657961041518741936153682137876660688862658360274241795419972937392634652196590809021638900209096854729105821765888 (-150736961809614446877/31250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_9 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 538016481174110484625641616805920261065539233329588224088770764548601767947220032188194300243775132096282023775045791835438253484637577061169785680378187549843736890236558534593715074812239322320654966344016620445550392558117286523337461074718979 (-2409556513512461554083/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_10 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 1316865259425424880689063599982199228083198875283106317887673506985342296249646982777360058226923938245372462720351616290354876357562037991720987366972830747049648000438524847355487493148747498234532095755509487054123047705820576549866653111779457 (-1180260013100626509/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_11 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 2136440420500640704064849266523895621600521859939777164224242353467438863203723116236049725750038499972398202011984034846069957661095312407691218995722925225573393161225772868378623045319797411658989134883848376913677381425743319156145543972782342 (-1216736773883669455533/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_12 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 666206193483774196388866182260583383064210746371632048263662961752619362013677552772861471585900131933851837866585004166160284582356502295509909588873048768430971612892926816926462906719177065189674250489731780236088728241538255378331340649480321 (-478799294700088269909/100000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_13 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 914061343058605987626197953809086987857523313454077528606151092234910505203561883977649105572073784699000120026744921074349136639499090048166609107841133581203694925435284762809892332921492082615541000322799326432255046225966752232642575584063750 (-2420281439171663899749/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_3_14 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 893445535482680741114378910302428263052113198533124352043336926227324478198451134827333774526049369818148129107693435115810606116907780278498808692554381644983360661622489584064466690415039915792765400488532114437529617933199785228977323069841670 (-30207153459979423281/6250000000000000000:ℚ) true)

private def tree_adv350B2Span11_3 : ChartTree 71 8 :=
  .split 0 true
    (.split 2 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350B2Span11_3_0)
          (.leaf leaf_adv350B2Span11_3_1))
        (.split 0 false
          (.leaf leaf_adv350B2Span11_3_2)
          (.leaf leaf_adv350B2Span11_3_3)))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350B2Span11_3_4)
          (.leaf leaf_adv350B2Span11_3_5))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350B2Span11_3_6)
            (.leaf leaf_adv350B2Span11_3_7))
          (.split 0 false
            (.leaf leaf_adv350B2Span11_3_8)
            (.leaf leaf_adv350B2Span11_3_9)))))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_adv350B2Span11_3_10)
        (.leaf leaf_adv350B2Span11_3_11))
      (.split 0 false
        (.leaf leaf_adv350B2Span11_3_12)
        (.split 2 true
          (.leaf leaf_adv350B2Span11_3_13)
          (.leaf leaf_adv350B2Span11_3_14))))

private theorem support_adv350B2Span11_3 : ∀ j, ((model_adv350B2Span11_3.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_3_0_valid : leaf_adv350B2Span11_3_0.Valid model_adv350B2Span11_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_adv350B2Span11_3_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_1_valid : leaf_adv350B2Span11_3_1.Valid model_adv350B2Span11_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B2Span11_3_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_2_valid : leaf_adv350B2Span11_3_2.Valid model_adv350B2Span11_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false false) leaf_adv350B2Span11_3_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_3_valid : leaf_adv350B2Span11_3_3.Valid model_adv350B2Span11_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false true) leaf_adv350B2Span11_3_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_4_valid : leaf_adv350B2Span11_3_4.Valid model_adv350B2Span11_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_adv350B2Span11_3_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_5_valid : leaf_adv350B2Span11_3_5.Valid model_adv350B2Span11_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_adv350B2Span11_3_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_6_valid : leaf_adv350B2Span11_3_6.Valid model_adv350B2Span11_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv350B2Span11_3_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_7_valid : leaf_adv350B2Span11_3_7.Valid model_adv350B2Span11_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv350B2Span11_3_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_8_valid : leaf_adv350B2Span11_3_8.Valid model_adv350B2Span11_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_adv350B2Span11_3_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_9_valid : leaf_adv350B2Span11_3_9.Valid model_adv350B2Span11_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_adv350B2Span11_3_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_10_valid : leaf_adv350B2Span11_3_10.Valid model_adv350B2Span11_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false false) leaf_adv350B2Span11_3_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_11_valid : leaf_adv350B2Span11_3_11.Valid model_adv350B2Span11_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true) leaf_adv350B2Span11_3_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_12_valid : leaf_adv350B2Span11_3_12.Valid model_adv350B2Span11_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false false) leaf_adv350B2Span11_3_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_13_valid : leaf_adv350B2Span11_3_13.Valid model_adv350B2Span11_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv350B2Span11_3_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_3_14_valid : leaf_adv350B2Span11_3_14.Valid model_adv350B2Span11_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true) leaf_adv350B2Span11_3_14 (by decide +kernel)

private theorem valid_adv350B2Span11_3 : tree_adv350B2Span11_3.Valid model_adv350B2Span11_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_3_0_valid,leaf_adv350B2Span11_3_1_valid⟩,⟨leaf_adv350B2Span11_3_2_valid,leaf_adv350B2Span11_3_3_valid⟩⟩,⟨⟨leaf_adv350B2Span11_3_4_valid,leaf_adv350B2Span11_3_5_valid⟩,⟨⟨leaf_adv350B2Span11_3_6_valid,leaf_adv350B2Span11_3_7_valid⟩,⟨leaf_adv350B2Span11_3_8_valid,leaf_adv350B2Span11_3_9_valid⟩⟩⟩⟩,⟨⟨leaf_adv350B2Span11_3_10_valid,leaf_adv350B2Span11_3_11_valid⟩,⟨leaf_adv350B2Span11_3_12_valid,⟨leaf_adv350B2Span11_3_13_valid,leaf_adv350B2Span11_3_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_3 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_3.orders model_adv350B2Span11_3.signs := by
    simpa only [model_adv350B2Span11_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_3.orders model_adv350B2Span11_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_3.orders model_adv350B2Span11_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_3.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_3_0_valid
    · exact cap_adv350B2Span11_3_1_valid
    · exact cap_adv350B2Span11_3_2_valid
    · exact cap_adv350B2Span11_3_3_valid
    · exact cap_adv350B2Span11_3_4_valid
    · exact cap_adv350B2Span11_3_5_valid
    · exact cap_adv350B2Span11_3_6_valid
    · exact cap_adv350B2Span11_3_7_valid
  have hExtra : model_adv350B2Span11_3.extra.eval (chartPoint p X)≤model_adv350B2Span11_3.extra.bound := by
    simp only [model_adv350B2Span11_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_3.signs i (model_adv350B2Span11_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_3 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_3 valid_adv350B2Span11_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,true]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_3 p ha hb X h

#print axioms solution
