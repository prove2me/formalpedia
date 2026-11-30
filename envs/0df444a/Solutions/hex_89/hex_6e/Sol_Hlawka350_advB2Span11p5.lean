-- Prove2me | solution 1 for Hlawka350.advB2Span11p5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:34:43.81545+00:00
-- url     : https://prove2.me/submissions/c4f096f7-7254-4f01-b47f-38bb37321f03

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
private def cap_adv350B2Span11_5_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(376919/50000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_5_0_valid : cap_adv350B2Span11_5_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_5_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_5_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_5_1_valid : cap_adv350B2Span11_5_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_5_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_5_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(8148761/100000000:ℚ),(750169/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_5_2_valid : cap_adv350B2Span11_5_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_5_2) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_5_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_5_3_valid : cap_adv350B2Span11_5_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_5_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_5_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(4430399/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_5_4_valid : cap_adv350B2Span11_5_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_5_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_5_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_5_5_valid : cap_adv350B2Span11_5_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_5_5) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_5_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_5_6_valid : cap_adv350B2Span11_5_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_5_6) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_5_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_5_7_valid : cap_adv350B2Span11_5_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_5_7) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_5_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_5_8_valid : cap_adv350B2Span11_5_8.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_5_8) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_5_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_5_9_valid : cap_adv350B2Span11_5_9.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_5_9) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_5_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_5_10_valid : cap_adv350B2Span11_5_10.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_5_10) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_5 : ChartReplay 64 127 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 278534636576370547075605130915675114236202929191922272686421596437139014200926765861962009220073615087932237250406587906789508255827660775514107790309708403663010708282490420239787675918542763694240230693174008035215686179398195417056789089270547598133624217381109422379730881522510945924032965074785234527553681644547831731443684671454764452521565787013086782721693050045752304193857610725421592450221822075258776086218948494118229622025775481858182896400382965129766195119580702461799672488597261738682655976232334032382686685850493295858999360253501500097707266189925788500408071568772407666609409464926088881620000853724567163189965138387704639651085418239513864653604446482582788685880405801611968654403516226168784899614515824858518986679442147427063949682826348956876887061506914681377416580646707666573393429513588441606398697888004415028375885045149445856791167806909641481552105636528714246177245095203151988625357817353841685263953099256988340408738179171917568395284180201987118063695217154980971614668799287167708076480686312318521423837484026420128519731220975284268758598042728482005260461108355531623960764692888483575927285621224850528944400637772064759146901770109063893063980881623452662447053825526676224307094744785209147176722141722652555531880953058415563832521193244811938965693770046226797005292800995372263697853466111943096741424990511957273560083653371843490790730396936844403376326761495775645582533954645863530503603748956367391986507548290837473732371396532524939047493253691482950182348800684632154689714223212262944918516002541757917514974843302445210125022055214720717524353497200574193003983051385201077315879365726883979210708537575609777875202947761562779074281589639729662247715260321341212001751346389380647538271490628998971179463101433244577114287884604504980677774449154989267507006995083704198346187160820915088953416281887857297294320061520420950133821214833328959162523718027558343284102136801458223902712553133571649128922693608768431835654811855703979535381467792577439812673994289003460219964867258446631715324981315695439934504701383555568149361306300248122260290155752962172460118325991841432251602754438411175842237307060776413336616922374221910052522552811673726002155893493791960195257003986660967165594826795496470895242857208075889825341127166105388740230839773789829154068213293887120261737489022936374245909193331194935931428146483748118539986617191370208707302992285170722766059788292317854273395512178533523876085132818216727500575592056789090319220052856104891012897554070703242730374447493293056739532396468391524987425820443608566968272345954902604538328081060036518646357418642664088049107395990909571136663089264542232129426323316750140342021622808744458729202745939212602982619186989173130013133461258799813490815226790483367340062728848504646930756336437636278297336249728668160575810983584280367756348786161571447699414698679751972060701442530722369714360970272882202541197628543493119651282965385237177679229626343326756783849725986161236485510576724753707761012264583950351649457835567767452521488112453550756261987838533073925771122564411579965617838366511255335416166747967865590935405514406389726457001033538246447191858128644578106060123260280465339845854966770221866140386183492898751726078537699290956304265545607 j.val
  caps := ![cap_adv350B2Span11_5_0,cap_adv350B2Span11_5_1,cap_adv350B2Span11_5_2,cap_adv350B2Span11_5_3,cap_adv350B2Span11_5_4,cap_adv350B2Span11_5_5,cap_adv350B2Span11_5_6,cap_adv350B2Span11_5_7,cap_adv350B2Span11_5_8,cap_adv350B2Span11_5_9,cap_adv350B2Span11_5_10]
  extra := asRow 0 0

private def leaf_adv350B2Span11_5_0 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 4221978702777184273738143824554296223172416366435589958312362147332536313225763610741604679764627827803663142345510817723070213158406923469009473569980227310397486518189445949317998164647881883942991996888862660819130161963614585504232710483083520 (-243136829263997829/50000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_1 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 4207506428623903141806723376344156405046953014774454381186201890989030377976247760550181237579590411077722774713827944302199930386534545046711522748880359446730151415855714547604765951338779032473012558593813760756038534678348706291525513730019456 (-60575846802481455621/12500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_2 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 4218866589369157333478903453573583863203012256930413058205077161269225348646740281038301505234082758891529486367544529011377488892809206475855816138246129229761401714427015987582606522109344445275795377038860812926235493278519958624372787228049667 (-30369700559279757231/6250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_3 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 4190178447055084417150004421640916465229931682219017093408873683866982443935587953570016693478195366488032938855646694628502428976174864496078548008839565867523918103190751267780296186606422083919563998991853274422962330607710652206485891287220483 (-1206527501511579955287/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_4 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 4200904729678313270333126911301839362183712265978241259008064110627979756677029432787527929293253881405854819672631122148608782872112241375373933815633493993491149341322597642771318921116623468209769009670465292935323795539541240019758462758809730 (-120961604797984148763/25000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_5 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3836534831751711358236908951347231438670807748801381385655516686727429447587084306207306830359174512294155359542831367210410373829691958711876256035699394260821782686598489138145762463739913857455758287826575974347827207070846802316141343811698945 (-1104698708459668341/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_6 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3483678667277771841577238426076593028599447742494160026705274281590533774465907971321739096654028879816291869534708045696920566440680762612070932154384124268636807617190672489574846609184633944462488665886258656012032868899865301647691998627061889 (-1003096693776578979/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_7 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 4027951203899501393587683926636447749458565890931848297698908003921629138543880209130801556208925310021520431745056530483443676395475334321867386483587365953342811493445590702567366354750793948132774501590352859726573964459152993348143168574324993 (-36244234260957183/7812500000000000:ℚ) true)
private def leaf_adv350B2Span11_5_8 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 4149218892101482001806833081160940284302736027560113533442929562646592495320504588126998672948828994634844959743396627339653375959333714712917142371805862731943509572776417532771443230763055326065725750468561706800748726001969690973028033774964865 (-14934169193500317/3125000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_9 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 4223419983678079146506570350749266975369183695051624547405709742431605286978027621872499014575355520653354472462862267794078654911986853597671311589338873964832884400022828807684020057015650934477473173973672344363593030555439122627105874555879553 (-121609911425038189959/25000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_10 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 4012552153880843168622543314775048382818781477448706514242978646486845635025229718789951346807736055435516547897510192200537145681495970418033145201114721919549500197870126805924164767746235085803122376081240193903140115289370675807768602179301505 (-588383551056089391/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_11 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3654261140893204837983209575978095220128109314415439290036202333797321988224705616872687072524468394991163065834210338084597637203238923513443233101110481614601970920432084215909611729816759883400440796559190952177243077505314955331188678308122753 (-586010143538370147333/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_12 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 4194048838729400234221465262814190892634335399116516046377586047768116246598669637768684268676179754932205891001912856214396565920974168475994034030989757686295969512394681577908578429790014978518688358788263423189032322608090354209714759256322176 (-48305677764190209/10000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_13 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 4050301085931945185178280190955005630475044149755368355040224027906877353059683416782052306767809174406934880792742513494496492379089842500980125721370589914212926263843354936129306700423948878381639859174911131019151432393150038974442954672701701 (-116625095634273249/25000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_14 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3962489795489899420007552304639579919801294027631485413882354553868794979968012796928281440112626351266530922554963246338387354814037907775366944531719079632310707519764494269127085119812302716499119701788330584128516386012787089029817767890387210 (-366952668918304881/78125000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_15 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3574886243149183583104717014437484449580713269795220781774381232946140210844413638418476505476401876139096942859312664149212988474691197976062181295473604306306770360418982615495582288139787954899921192470432562280587831031994935573374826559963402 (-58470627860519709/12500000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_16 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 3945454737711362083219192245922332210837220471615489370759104944863471550701302396383095642505875470235481979717933557063354041622774815151924682661532693942849673940726464662442660669881784071866968826091839898758473985156939202254244198418874629 (-484509905402550148419/100000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_17 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 2785702771840984956322077178048797494989688689848867057886694466889638716393040337126406483153582793864754494177139382299417108410366174710960663132623279498027101427504521614576868234503706324039072561535462727527447513119224611084694290354655493 (-2429649978453467659089/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_18 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 2377706087140698348748614490160960652190181883794386028242607217926819770597573538917913344177062576126435007306500013956350844747778141174458987365100392276966940038334098849265102860973584620352256669584048085134490085136912084888396873825386762 (-300861783773177847921/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_5_19 : ReplayLeaf 127 11 := (decodeReplayLeaf 16 2013468637860156260168251966361148976056986158909826147549605133362018229109180675357898099981123221770172335296304691710643944113223017787936566449892410579642879071535403424663433038834735963883939547878076989149114334732485129032223616522912010 (-301404781062318547851/62500000000000000000:ℚ) true)

private def tree_adv350B2Span11_5 : ChartTree 127 11 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.split 0 true
                (.split 1 true
                  (.split 1 false
                    (.split 0 false
                      (.leaf leaf_adv350B2Span11_5_0)
                      (.leaf leaf_adv350B2Span11_5_1))
                    (.leaf leaf_adv350B2Span11_5_2))
                  (.leaf leaf_adv350B2Span11_5_3))
                (.leaf leaf_adv350B2Span11_5_4))
              (.leaf leaf_adv350B2Span11_5_5))
            (.leaf leaf_adv350B2Span11_5_6))
          (.leaf leaf_adv350B2Span11_5_7))
        (.leaf leaf_adv350B2Span11_5_8))
      (.split 1 true
        (.leaf leaf_adv350B2Span11_5_9)
        (.split 0 true
          (.leaf leaf_adv350B2Span11_5_10)
          (.leaf leaf_adv350B2Span11_5_11))))
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350B2Span11_5_12)
          (.leaf leaf_adv350B2Span11_5_13))
        (.split 1 true
          (.leaf leaf_adv350B2Span11_5_14)
          (.leaf leaf_adv350B2Span11_5_15)))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350B2Span11_5_16)
          (.leaf leaf_adv350B2Span11_5_17))
        (.split 1 true
          (.leaf leaf_adv350B2Span11_5_18)
          (.leaf leaf_adv350B2Span11_5_19))))

private theorem support_adv350B2Span11_5 : ∀ j, ((model_adv350B2Span11_5.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_5_0_valid : leaf_adv350B2Span11_5_0.Valid model_adv350B2Span11_5 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv350B2Span11_5_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_1_valid : leaf_adv350B2Span11_5_1.Valid model_adv350B2Span11_5 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B2Span11_5_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_2_valid : leaf_adv350B2Span11_5_2.Valid model_adv350B2Span11_5 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_5_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_3_valid : leaf_adv350B2Span11_5_3.Valid model_adv350B2Span11_5 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_5_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_4_valid : leaf_adv350B2Span11_5_4.Valid model_adv350B2Span11_5 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv350B2Span11_5_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_5_valid : leaf_adv350B2Span11_5_5.Valid model_adv350B2Span11_5 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_5_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_6_valid : leaf_adv350B2Span11_5_6.Valid model_adv350B2Span11_5 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_5_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_7_valid : leaf_adv350B2Span11_5_7.Valid model_adv350B2Span11_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_5_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_8_valid : leaf_adv350B2Span11_5_8.Valid model_adv350B2Span11_5 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B2Span11_5_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_9_valid : leaf_adv350B2Span11_5_9.Valid model_adv350B2Span11_5 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B2Span11_5_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_10_valid : leaf_adv350B2Span11_5_10.Valid model_adv350B2Span11_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_adv350B2Span11_5_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_11_valid : leaf_adv350B2Span11_5_11.Valid model_adv350B2Span11_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv350B2Span11_5_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_12_valid : leaf_adv350B2Span11_5_12.Valid model_adv350B2Span11_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv350B2Span11_5_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_13_valid : leaf_adv350B2Span11_5_13.Valid model_adv350B2Span11_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_5_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_14_valid : leaf_adv350B2Span11_5_14.Valid model_adv350B2Span11_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) leaf_adv350B2Span11_5_14 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_15_valid : leaf_adv350B2Span11_5_15.Valid model_adv350B2Span11_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_adv350B2Span11_5_15 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_16_valid : leaf_adv350B2Span11_5_16.Valid model_adv350B2Span11_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_adv350B2Span11_5_16 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_17_valid : leaf_adv350B2Span11_5_17.Valid model_adv350B2Span11_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_adv350B2Span11_5_17 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_18_valid : leaf_adv350B2Span11_5_18.Valid model_adv350B2Span11_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_adv350B2Span11_5_18 (by decide +kernel)
private theorem leaf_adv350B2Span11_5_19_valid : leaf_adv350B2Span11_5_19.Valid model_adv350B2Span11_5 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_adv350B2Span11_5_19 (by decide +kernel)

private theorem valid_adv350B2Span11_5 : tree_adv350B2Span11_5.Valid model_adv350B2Span11_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_5_0_valid,leaf_adv350B2Span11_5_1_valid⟩,leaf_adv350B2Span11_5_2_valid⟩,leaf_adv350B2Span11_5_3_valid⟩,leaf_adv350B2Span11_5_4_valid⟩,leaf_adv350B2Span11_5_5_valid⟩,leaf_adv350B2Span11_5_6_valid⟩,leaf_adv350B2Span11_5_7_valid⟩,leaf_adv350B2Span11_5_8_valid⟩,⟨leaf_adv350B2Span11_5_9_valid,⟨leaf_adv350B2Span11_5_10_valid,leaf_adv350B2Span11_5_11_valid⟩⟩⟩,⟨⟨⟨leaf_adv350B2Span11_5_12_valid,leaf_adv350B2Span11_5_13_valid⟩,⟨leaf_adv350B2Span11_5_14_valid,leaf_adv350B2Span11_5_15_valid⟩⟩,⟨⟨leaf_adv350B2Span11_5_16_valid,leaf_adv350B2Span11_5_17_valid⟩,⟨leaf_adv350B2Span11_5_18_valid,leaf_adv350B2Span11_5_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_5 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_5.orders model_adv350B2Span11_5.signs := by
    simpa only [model_adv350B2Span11_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_5.orders model_adv350B2Span11_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_5.orders model_adv350B2Span11_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_5.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_5_0_valid
    · exact cap_adv350B2Span11_5_1_valid
    · exact cap_adv350B2Span11_5_2_valid
    · exact cap_adv350B2Span11_5_3_valid
    · exact cap_adv350B2Span11_5_4_valid
    · exact cap_adv350B2Span11_5_5_valid
    · exact cap_adv350B2Span11_5_6_valid
    · exact cap_adv350B2Span11_5_7_valid
    · exact cap_adv350B2Span11_5_8_valid
    · exact cap_adv350B2Span11_5_9_valid
    · exact cap_adv350B2Span11_5_10_valid
  have hExtra : model_adv350B2Span11_5.extra.eval (chartPoint p X)≤model_adv350B2Span11_5.extra.bound := by
    simp only [model_adv350B2Span11_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_5.signs i (model_adv350B2Span11_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_5 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_5 valid_adv350B2Span11_5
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_5 p ha hb X h

#print axioms solution
