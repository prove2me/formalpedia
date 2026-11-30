-- Prove2me | solution 1 for Hlawka330.advB0Span2p81
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:29:15.201872+00:00
-- url     : https://prove2.me/submissions/a6bdf6d8-e6bf-466e-9e69-2558244662b8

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
private def cap_adv330B0Span2p81_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p81_0_0_valid : cap_adv330B0Span2p81_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p81_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p81_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p81_0_1_valid : cap_adv330B0Span2p81_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p81_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p81_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p81_0_2_valid : cap_adv330B0Span2p81_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p81_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p81_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p81_0_3_valid : cap_adv330B0Span2p81_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p81_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p81_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p81_0_4_valid : cap_adv330B0Span2p81_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p81_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p81_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p81_0_5_valid : cap_adv330B0Span2p81_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p81_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p81_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p81_0_6_valid : cap_adv330B0Span2p81_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p81_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p81_0 : ChartReplay 64 62 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 536068638164127647228313314805496965936816447184221391964032573408361244290256275349307135323005853111643243360499087444739838963586684655747923108139225986273168933157935433841238586635830769711940720754918307525327994095551489674345668840149814150270603506263493817455129519123452290262793015661928565626552581179164731443599413866617233242058061683666769136110938412588554462953178349848131631480581215048460757195008206339163171566063110627790918921877856096262530000305444729304698117934262423295770057844730249225103576871431422419031284137357121644089273257226470975920287282491605845743603136586592240329375857188376271041246246453715925139628542775172299176093802322231676673582080866102603375930739321395310724439001285714503957740724529320213542994364016181608816167567066892643879653802262439128101476582085907683543789999524487937793565790670629830286030048587026675075363084074671301508801507824311467693730230211161437509301641871293774188368840409803459552172997048980418339581375506167716139590036484183476808286382468695761987329120377714027798632248133560763964595640001728362475294493460990358719191424212345311803427208002683997944971920658653308683451127746596330571629681241713189014163018759896846152387801197340898599488459361934098118064385476422949791045288501095056996839159628375794730186513902244806589846688192593492351675895752371273724997326290936498103680272833618058919974767592865882287523146146801085953952921203775630194063719802126112899594755066857817687743843106104510959938963399689116108921631042375202556464012649930918474762647383891383125187047031434978141544 j.val
  caps := ![cap_adv330B0Span2p81_0_0,cap_adv330B0Span2p81_0_1,cap_adv330B0Span2p81_0_2,cap_adv330B0Span2p81_0_3,cap_adv330B0Span2p81_0_4,cap_adv330B0Span2p81_0_5,cap_adv330B0Span2p81_0_6]
  extra := asRow 0 0

private def leaf_adv330B0Span2p81_0_0 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 487659948740178585863655779990906073801073300153720536841492511176495243168398743552940180590213944673809770065342735625012340411788513926360296959019363213405813250776575790761930027972147954130883910095032021700728745978894176998036661892894976 (-2077226392784784784833/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_0_1 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 729384171607153793565618304249876136403260255469252327200194448696528992371915519038080975127423232691937949208331737072331724545314791641034372727254443992362329992401253775859308749604960641932742358660096692602252427578031339633652589985718402 (-2091735742058594226951/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_0_2 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 961253876597205060608275405457520189326260413989145992625567226535338597174312911415362592712142486326425110706501982669019154878974453239448367333232629800851597371252375994444847253180716557729876681195521537973146125606065466327041151121338626 (-417420770329842975231/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_0_3 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 894083216456687504386097469885199891240854763322747811202471550737348967623665784132045805750922310451690778412797677326054499043214770491271525130580810850474166136728817192957622747839362646724579402872404405128215019164221078708518710186111234 (-2092235452400266051353/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_0_4 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 3491800777701784306354376400057129545827546224013118896811297554634311589075812891231411410170007770354039694561941374206544747554421773103496836497553569253648567465590036983565304336150337960697484695517696447739213880015589642171892521263657090 (-2010870773491435137/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_0_5 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 3330047276134112359189955647651210643453620830283671460563119724856215555209523573555420385840355736681667071436426950908659108168569115082652844556594096464650341524373836306740372074472455216286284743918128432903699234844175124031945065311010946 (-2087678172478279937589/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_0_6 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2727674480426572966697430365493676272458977170244700483305415840332578069427626854432302289978341271984720094103577914706496047114819833251620720793827816542132417276523287917774865464145460927838947056323341483185653944905454751390367407796424834 (-254570850435901411683/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_0_7 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2400404398974191990829618059266323034910100259812541755005589466650424731340316620088714158539525932990408955990848215976273556518188301556336474331188346036467122328261983379848269164093570587304667013013066936602251995131612369396037630110216322 (-418575620743863398187/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_0_8 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1897720112088746142887283492949254042770000417155048766513018281319355647252458643363121957549373931873546835657646233619231753264494164366645715933838819680925869038407788027040878478717875007558638630623182119943825010991921601312854970097029249 (-2056986515332534540857/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_0_9 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1506630881250173880655358014557777051021812733322710190193170824770291625306439918075748312296189197000514545615695050874911500534347451685539099203364327956651754943032134698373265513897581513464708815118299405578961567235495843643851442577637636 (-1032144145471175487363/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_0_10 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1541093836626297871267596362763191780581440751300118373585493042336928986465417345615896463993061231702935029075994091239045140152304550686960027109841272355042767267156966641567207989926039090644115495218540268651895761685203590646489124371521796 (-1031744920494141089823/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_0_11 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1311433197933382853910075692112299008893798544183815765817728833936367716651184182572360935453646051286405642618879505934462521082138054278054344642215852665993559894590239170425499147761211301384889144711836712996158437710788277106683310380159236 (-104839537074517367559/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_0_12 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 3425178613842234740940021105105142857446808881085116526442234526123311969970488322808667059963655634186793884430904358268437874106233788653143004417402318722681262737504715934460976133167252915823249812456494623169199732096768474605506469773230209 (-1972504162277265441/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p81_0 : ChartTree 62 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p81_0_0)
          (.split 2 false
            (.leaf leaf_adv330B0Span2p81_0_1)
            (.split 2 true
              (.leaf leaf_adv330B0Span2p81_0_2)
              (.leaf leaf_adv330B0Span2p81_0_3))))
        (.leaf leaf_adv330B0Span2p81_0_4))
      (.split 2 false
        (.leaf leaf_adv330B0Span2p81_0_5)
        (.split 0 false
          (.leaf leaf_adv330B0Span2p81_0_6)
          (.leaf leaf_adv330B0Span2p81_0_7))))
    (.split 0 false
      (.leaf leaf_adv330B0Span2p81_0_8)
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv330B0Span2p81_0_9)
          (.split 2 true
            (.leaf leaf_adv330B0Span2p81_0_10)
            (.leaf leaf_adv330B0Span2p81_0_11)))
        (.leaf leaf_adv330B0Span2p81_0_12)))

private theorem support_adv330B0Span2p81_0 : ∀ j, ((model_adv330B0Span2p81_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p81_0_0_valid : leaf_adv330B0Span2p81_0_0.Valid model_adv330B0Span2p81_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p81_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_0_1_valid : leaf_adv330B0Span2p81_0_1.Valid model_adv330B0Span2p81_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_adv330B0Span2p81_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_0_2_valid : leaf_adv330B0Span2p81_0_2.Valid model_adv330B0Span2p81_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p81_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_0_3_valid : leaf_adv330B0Span2p81_0_3.Valid model_adv330B0Span2p81_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_adv330B0Span2p81_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_0_4_valid : leaf_adv330B0Span2p81_0_4.Valid model_adv330B0Span2p81_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p81_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_0_5_valid : leaf_adv330B0Span2p81_0_5.Valid model_adv330B0Span2p81_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv330B0Span2p81_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_0_6_valid : leaf_adv330B0Span2p81_0_6.Valid model_adv330B0Span2p81_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_adv330B0Span2p81_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_0_7_valid : leaf_adv330B0Span2p81_0_7.Valid model_adv330B0Span2p81_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_adv330B0Span2p81_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_0_8_valid : leaf_adv330B0Span2p81_0_8.Valid model_adv330B0Span2p81_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv330B0Span2p81_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_0_9_valid : leaf_adv330B0Span2p81_0_9.Valid model_adv330B0Span2p81_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_adv330B0Span2p81_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_0_10_valid : leaf_adv330B0Span2p81_0_10.Valid model_adv330B0Span2p81_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p81_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_0_11_valid : leaf_adv330B0Span2p81_0_11.Valid model_adv330B0Span2p81_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) leaf_adv330B0Span2p81_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_0_12_valid : leaf_adv330B0Span2p81_0_12.Valid model_adv330B0Span2p81_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_adv330B0Span2p81_0_12 (by decide +kernel)

private theorem valid_adv330B0Span2p81_0 : tree_adv330B0Span2p81_0.Valid model_adv330B0Span2p81_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p81_0_0_valid,⟨leaf_adv330B0Span2p81_0_1_valid,⟨leaf_adv330B0Span2p81_0_2_valid,leaf_adv330B0Span2p81_0_3_valid⟩⟩⟩,leaf_adv330B0Span2p81_0_4_valid⟩,⟨leaf_adv330B0Span2p81_0_5_valid,⟨leaf_adv330B0Span2p81_0_6_valid,leaf_adv330B0Span2p81_0_7_valid⟩⟩⟩,⟨leaf_adv330B0Span2p81_0_8_valid,⟨⟨leaf_adv330B0Span2p81_0_9_valid,⟨leaf_adv330B0Span2p81_0_10_valid,leaf_adv330B0Span2p81_0_11_valid⟩⟩,leaf_adv330B0Span2p81_0_12_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p81_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p81_0.orders model_adv330B0Span2p81_0.signs := by
    simpa only [model_adv330B0Span2p81_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p81_0.orders model_adv330B0Span2p81_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p81_0.orders model_adv330B0Span2p81_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p81_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p81_0_0_valid
    · exact cap_adv330B0Span2p81_0_1_valid
    · exact cap_adv330B0Span2p81_0_2_valid
    · exact cap_adv330B0Span2p81_0_3_valid
    · exact cap_adv330B0Span2p81_0_4_valid
    · exact cap_adv330B0Span2p81_0_5_valid
    · exact cap_adv330B0Span2p81_0_6_valid
  have hExtra : model_adv330B0Span2p81_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p81_0.extra.bound := by
    simp only [model_adv330B0Span2p81_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p81_0.signs i (model_adv330B0Span2p81_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p81_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p81_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p81_0 valid_adv330B0Span2p81_0
private def cap_adv330B0Span2p81_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p81_1_5_valid : cap_adv330B0Span2p81_1_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p81_1_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p81_1 : ChartReplay 64 14 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 102588163989749453079031442475224836298484233718923510656820105139596273913854866955526222044877402896329666076576739449631325406464956635717913415925357052929046311216832158601734197332417305625559674301701561288671714140783751055700279388468573556193167485802803513115529870727018037820915866267029859284568400320187700196586526140050856542656244679650047564905 j.val
  caps := ![cap_adv330B0Span2p81_0_0,cap_adv330B0Span2p81_0_2,cap_adv330B0Span2p81_0_1,cap_adv330B0Span2p81_0_5,cap_adv330B0Span2p81_0_6,cap_adv330B0Span2p81_1_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p81_1_0 : ReplayLeaf 14 6 := (decodeReplayLeaf 16 428604678915378448814341463427630005473947685589999163765564199702826624800021275397302311092894382465109289829699770557443382200938474408376379038269693489611202597338921594034604049618608877385094476676539837287662334284853511250681678314811648 (-1032468940778004127041/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_1_1 : ReplayLeaf 14 6 := (decodeReplayLeaf 16 956134638751019448075376050200533840394666674391520027128812390652567067865175631897081575581269633278080006491711023799094689797960522350612449739412984972599577114405839461706665104756384602638986694455262854250942326172411936790248870890643586 (-1016177399361514839321/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_1_2 : ReplayLeaf 14 6 := (decodeReplayLeaf 16 2006442946965588080563562777946884857392676861778791439274312728351925888658139977030745299005279411333897554112378474833373763480956109184908600681453384119563343267908777728959691613159602188816189815650708971946099920032820423496458680793342081 (-249994873054741326903/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_1_3 : ReplayLeaf 14 6 := (decodeReplayLeaf 16 2886972225210023799581322452975462838922357703645412566816697810748102553001376969781933094716534457805686017495058932734324975436257853053658747715385618553128419185382792352269422983262614701312632562319882848888053888268857777551989052409954433 (-2086446487064161780929/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p81_1_4 : ReplayLeaf 14 6 := (decodeReplayLeaf 16 1977684530030655712272526017817788165969206814934392968578354717228391891681074535260233291575544270748830258824839945172167918107208403241544775201701155543860266590339965639343551459129675651941335665637405799829045904342432863538845711135600901 (-2065143857307159303681/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p81_1 : ChartTree 14 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p81_1_0)
          (.leaf leaf_adv330B0Span2p81_1_1))
        (.leaf leaf_adv330B0Span2p81_1_2))
      (.leaf leaf_adv330B0Span2p81_1_3))
    (.leaf leaf_adv330B0Span2p81_1_4)

private theorem support_adv330B0Span2p81_1 : ∀ j, ((model_adv330B0Span2p81_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p81_1_0_valid : leaf_adv330B0Span2p81_1_0.Valid model_adv330B0Span2p81_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p81_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_1_1_valid : leaf_adv330B0Span2p81_1_1.Valid model_adv330B0Span2p81_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p81_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_1_2_valid : leaf_adv330B0Span2p81_1_2.Valid model_adv330B0Span2p81_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p81_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_1_3_valid : leaf_adv330B0Span2p81_1_3.Valid model_adv330B0Span2p81_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p81_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p81_1_4_valid : leaf_adv330B0Span2p81_1_4.Valid model_adv330B0Span2p81_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p81_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv330B0Span2p81_1_4 (by decide +kernel)

private theorem valid_adv330B0Span2p81_1 : tree_adv330B0Span2p81_1.Valid model_adv330B0Span2p81_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p81_1_0_valid,leaf_adv330B0Span2p81_1_1_valid⟩,leaf_adv330B0Span2p81_1_2_valid⟩,leaf_adv330B0Span2p81_1_3_valid⟩,leaf_adv330B0Span2p81_1_4_valid⟩

theorem middlePrimal_replay_adv330B0Span2p81_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p81_1.orders model_adv330B0Span2p81_1.signs := by
    simpa only [model_adv330B0Span2p81_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p81_1.orders model_adv330B0Span2p81_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p81_1.orders model_adv330B0Span2p81_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p81_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p81_0_0_valid
    · exact cap_adv330B0Span2p81_0_2_valid
    · exact cap_adv330B0Span2p81_0_1_valid
    · exact cap_adv330B0Span2p81_0_5_valid
    · exact cap_adv330B0Span2p81_0_6_valid
    · exact cap_adv330B0Span2p81_1_5_valid
  have hExtra : model_adv330B0Span2p81_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p81_1.extra.bound := by
    simp only [model_adv330B0Span2p81_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p81_1.signs i (model_adv330B0Span2p81_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p81_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p81_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p81_1 valid_adv330B0Span2p81_1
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
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p81_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p81_1 p ha hb X h

#print axioms solution
