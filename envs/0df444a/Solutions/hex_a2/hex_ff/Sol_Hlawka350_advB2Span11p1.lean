-- Prove2me | solution 1 for Hlawka350.advB2Span11p1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:34:37.316487+00:00
-- url     : https://prove2.me/submissions/3f5e5855-0ffe-4d37-b197-10e4d67ab5f1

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
private def cap_adv350B2Span11_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_1_0_valid : cap_adv350B2Span11_1_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_1_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_1_1_valid : cap_adv350B2Span11_1_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_1_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_1_2_valid : cap_adv350B2Span11_1_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_1_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_1_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_1_3_valid : cap_adv350B2Span11_1_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_1_3) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_1_4_valid : cap_adv350B2Span11_1_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_1_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_1_5_valid : cap_adv350B2Span11_1_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_1_5) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_1_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_1_6_valid : cap_adv350B2Span11_1_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_1_6) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_1_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_1_7_valid : cap_adv350B2Span11_1_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_1_7) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_1 : ChartReplay 64 78 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 840885908658336625050523979081154337796286179244525931307759054835133057279553682749373020619220015332583259598738167086896487379516443994441071043187803109714096248066111355205196357839473561622451579983038015944137441572037831772514760513897809348027700673899881942306972175550709564828350587357974227041275765614599628169128228906635824321375761557217077257132175155535044356262463257657841088471594342362339044415480538894990923543412810062012976461621750815831786303216922013541840900426425724840832573811104986742992455810841302990351971957288990729055875158514048713773504309822321860552119864594667380743127830921777027186252391230248286261192742878887564674183976856073251195554243914082185419205976929586838673101397531272075191783522999879066215217255812758642776884230897908276069879699140768532452923758275340081787842709128073967659965173694055255571271513750381630103101937570793174664208707213936447491820493766448802428790223892604245261247750639569998301966250129124863061743367954209682117812128738219861095422991412994093682960028479955781036524413926659244047190844341434621712222618898370102618042946624306960493647218878093546035888039123242224516156794757052543726609549524174246976701448919008573215171593728971433916287739738774264287514799537811200728311827298143390591040815590938502267761193525418293217773335169750107943622639169394434867436676189753146042884588531588704683643525654566088678421847249201081363028410833432551551519145085504644086721496926951540714632893444763046240935660792570666521847452777055697220356894715259082128511205660971670011615717116688722945007576611270112613107110852848124860436918883555360202636678456102483099781122989018796172347930614450890927366158588109186906929979212739499294034761555398530558884343411957139385439574652755941319951952176235113178125839302130575601296249214224620961432508457246587189554907468132472414389908812067777449978786743661078272873804356661097053298613047844774133156232578275957735337787032252401914614512823914297393118 j.val
  caps := ![cap_adv350B2Span11_1_0,cap_adv350B2Span11_1_1,cap_adv350B2Span11_1_2,cap_adv350B2Span11_1_3,cap_adv350B2Span11_1_4,cap_adv350B2Span11_1_5,cap_adv350B2Span11_1_6,cap_adv350B2Span11_1_7]
  extra := asRow 0 0

private def leaf_adv350B2Span11_1_0 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 395647418501447564169968283876080253386518887091510322123677164508483895136682435143103244891634627507249774999876817538975117134804034829307527466141600245622511146166239123942939683337290477225415190384358629796137314188943958306939999346204928 (-2403606458129887743/500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_1 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1055720704992000696654102468036317187423890634627112673285825717999289298071355410012759028663716051205110191291217695541288393692393854935974443509643095022229258440732549293338440200681419356076402143263065499126607314768394226042119724048597248 (-3036615413264856081/625000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_2 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 331357001985826977583131255186544893554692603831804147401637023676128458538441165999230361727590758360541191052038412174877154874514579443855526503951090616481163631289898575330467875450753575531958581473973439810467361951012116029264415671439489 (-2400369638379484832427/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_3 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 386703761814828127309079227807687625463543887932608287160276481354821639207541163633956468517931626053374745066844344236061637977190403013123467896384057960571350881838316144408926428338087602759692789812259036636062591636594670375057536084566272 (-239586604750826359707/50000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_4 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 383125538569784070483671985693324525096040999248679562672394827187712451473920989222405580575636006653103453818897657464982554854793920069717115515222265591994015265642203159727145917237292429336982068542301093148574680948726007384466163850997889 (-2368909595389136016201/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_5 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1593823583118913498226804147335875992401122624911638404162878668145344803588138932485080413643069457168474974164991216545408762319792171948552139812275857077182746891416441972247317424760614209400964483303117152451150980224394130744515932417081473 (-303871706029178822193/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_6 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1615632522480489971487924913654823161911209970535399955052311394969830069719430015405523541645204641281979662261687423346033931370940484342068045653461412248479961469168367220356441946460659463692823222104514337981737718929737257474211186967707910 (-299621100203430876591/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_7 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 656420205083306968718661990102361422305351266382167770522504814302929549099294961133645605208544486366504567906862588104495446034697336803668636518302493979731712295058580460351464201854638027198870819091594526046368701145230924527315328654246150 (-1174997641345642959/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_8 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1092209903253915313389839871371054511065058390304685088414432657129755945255170012928346847274227384769662344904589745655096176964336009651920888751914033871550879737654402703139401849239495706615438538004353445033958930881195821435993010602361094 (-2391044198428206404109/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_9 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 672290912935365091652250530471896214520904016430831456219950088980719501683836119014456322290272650066047577696749024980241508865727426919726200713121719469381756676131360271295901206963883137176087086992004943193215820321899809719928911699767558 (-2408801934344767574319/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_10 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 974091966275803100743301465978341862850690962302672897845549036296562082383745442038199438941553257217170543426960438945761104484213373735416606870979537809442100838680279090759789411486898361453519847683279967959925159125123916015086313723187463 (-2432870599593183169113/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_11 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 969728766659806962358875041209763417618317471106784732147363104277102316721271519518242432363801899994018750671265839760085953402327210255081219455920610251668057635109136319950188596513161681889862523624828452768392987386752596374956469552808199 (-240844654158441995259/50000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_12 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1109214017277974882524035376637168047586378599987583219226748472049946451927354488322809898168176567133994773294338610302085087767628385377877355045281197785637641399975640092018142644446842426959939892860975120907294532863947188737593632477806854 (-2428556072685632882601/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_13 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 319320194057223815273235695045229342292061914437138370234404548931047040654453861380082002139166997109526080233390489149907149365931077937769241045536835311043630929176483010295422192623146305849589613928603604115437269700905849936463682415915270 (-1204552702173798594561/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_14 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1374119852790170540746544617141756320971020013061928878835984278544246104908115548017202518314159129436655595919320109414200206985852397587415617285394478732331954752151820474769118685518911786328855247922042210426788072843599524418416189725991175 (-597473037423501554859/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_1_15 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 560299683062226736707418762039582121672860585927852924843196420579546231448442192805005509869305838724959400534334804173834861286643134214390876379168432675168449831032954652076663213514174943878492687475187829524744657910352604263728825485201671 (-2395123184136815001069/500000000000000000000:ℚ) true)

private def tree_adv350B2Span11_1 : ChartTree 78 8 :=
  .split 0 false
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350B2Span11_1_0)
          (.leaf leaf_adv350B2Span11_1_1))
        (.leaf leaf_adv350B2Span11_1_2))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350B2Span11_1_3)
          (.leaf leaf_adv350B2Span11_1_4))
        (.leaf leaf_adv350B2Span11_1_5)))
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 1 true
            (.leaf leaf_adv350B2Span11_1_6)
            (.leaf leaf_adv350B2Span11_1_7))
          (.split 1 true
            (.leaf leaf_adv350B2Span11_1_8)
            (.leaf leaf_adv350B2Span11_1_9)))
        (.split 2 false
          (.leaf leaf_adv350B2Span11_1_10)
          (.leaf leaf_adv350B2Span11_1_11)))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350B2Span11_1_12)
          (.leaf leaf_adv350B2Span11_1_13))
        (.split 2 false
          (.leaf leaf_adv350B2Span11_1_14)
          (.leaf leaf_adv350B2Span11_1_15))))

private theorem support_adv350B2Span11_1 : ∀ j, ((model_adv350B2Span11_1.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_1_0_valid : leaf_adv350B2Span11_1_0.Valid model_adv350B2Span11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv350B2Span11_1_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_1_valid : leaf_adv350B2Span11_1_1.Valid model_adv350B2Span11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B2Span11_1_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_2_valid : leaf_adv350B2Span11_1_2.Valid model_adv350B2Span11_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv350B2Span11_1_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_3_valid : leaf_adv350B2Span11_1_3.Valid model_adv350B2Span11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true false) leaf_adv350B2Span11_1_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_4_valid : leaf_adv350B2Span11_1_4.Valid model_adv350B2Span11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_adv350B2Span11_1_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_5_valid : leaf_adv350B2Span11_1_5.Valid model_adv350B2Span11_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 true true) leaf_adv350B2Span11_1_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_6_valid : leaf_adv350B2Span11_1_6.Valid model_adv350B2Span11_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_adv350B2Span11_1_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_7_valid : leaf_adv350B2Span11_1_7.Valid model_adv350B2Span11_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350B2Span11_1_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_8_valid : leaf_adv350B2Span11_1_8.Valid model_adv350B2Span11_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv350B2Span11_1_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_9_valid : leaf_adv350B2Span11_1_9.Valid model_adv350B2Span11_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_adv350B2Span11_1_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_10_valid : leaf_adv350B2Span11_1_10.Valid model_adv350B2Span11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_adv350B2Span11_1_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_11_valid : leaf_adv350B2Span11_1_11.Valid model_adv350B2Span11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_adv350B2Span11_1_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_12_valid : leaf_adv350B2Span11_1_12.Valid model_adv350B2Span11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false) leaf_adv350B2Span11_1_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_13_valid : leaf_adv350B2Span11_1_13.Valid model_adv350B2Span11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_1_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_14_valid : leaf_adv350B2Span11_1_14.Valid model_adv350B2Span11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 2 false false) leaf_adv350B2Span11_1_14 (by decide +kernel)
private theorem leaf_adv350B2Span11_1_15_valid : leaf_adv350B2Span11_1_15.Valid model_adv350B2Span11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 2 false true) leaf_adv350B2Span11_1_15 (by decide +kernel)

private theorem valid_adv350B2Span11_1 : tree_adv350B2Span11_1.Valid model_adv350B2Span11_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_1_0_valid,leaf_adv350B2Span11_1_1_valid⟩,leaf_adv350B2Span11_1_2_valid⟩,⟨⟨leaf_adv350B2Span11_1_3_valid,leaf_adv350B2Span11_1_4_valid⟩,leaf_adv350B2Span11_1_5_valid⟩⟩,⟨⟨⟨⟨leaf_adv350B2Span11_1_6_valid,leaf_adv350B2Span11_1_7_valid⟩,⟨leaf_adv350B2Span11_1_8_valid,leaf_adv350B2Span11_1_9_valid⟩⟩,⟨leaf_adv350B2Span11_1_10_valid,leaf_adv350B2Span11_1_11_valid⟩⟩,⟨⟨leaf_adv350B2Span11_1_12_valid,leaf_adv350B2Span11_1_13_valid⟩,⟨leaf_adv350B2Span11_1_14_valid,leaf_adv350B2Span11_1_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_1 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_1.orders model_adv350B2Span11_1.signs := by
    simpa only [model_adv350B2Span11_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_1.orders model_adv350B2Span11_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_1.orders model_adv350B2Span11_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_1.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_1_0_valid
    · exact cap_adv350B2Span11_1_1_valid
    · exact cap_adv350B2Span11_1_2_valid
    · exact cap_adv350B2Span11_1_3_valid
    · exact cap_adv350B2Span11_1_4_valid
    · exact cap_adv350B2Span11_1_5_valid
    · exact cap_adv350B2Span11_1_6_valid
    · exact cap_adv350B2Span11_1_7_valid
  have hExtra : model_adv350B2Span11_1.extra.eval (chartPoint p X)≤model_adv350B2Span11_1.extra.bound := by
    simp only [model_adv350B2Span11_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_1.signs i (model_adv350B2Span11_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_1 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_1 valid_adv350B2Span11_1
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_1 p ha hb X h

#print axioms solution
