-- Prove2me | solution 1 for Hlawka350.advB2Span11p14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:35:03.184613+00:00
-- url     : https://prove2.me/submissions/2fb7c9c6-a0bc-4e32-ab68-a01b9cad6198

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
private def cap_adv350B2Span11_25_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_25_0_valid : cap_adv350B2Span11_25_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_25_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_25_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(376919/50000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_25_1_valid : cap_adv350B2Span11_25_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_25_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_25_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(8148761/100000000:ℚ),(750169/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_25_2_valid : cap_adv350B2Span11_25_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_25_2) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_25_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_25_3_valid : cap_adv350B2Span11_25_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_25_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_25_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(4430399/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_25_4_valid : cap_adv350B2Span11_25_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_25_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_25_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_25_5_valid : cap_adv350B2Span11_25_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_25_5) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_25_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_25_6_valid : cap_adv350B2Span11_25_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_25_6) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_25_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_25_7_valid : cap_adv350B2Span11_25_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_25_7) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_25_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_25_8_valid : cap_adv350B2Span11_25_8.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_25_8) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_25_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_25_9_valid : cap_adv350B2Span11_25_9.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_25_9) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_25_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_25_10_valid : cap_adv350B2Span11_25_10.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_25_10) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_25 : ChartReplay 64 117 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 20230262598628393001559665979784799386876024777448829823162483529282946717400846841180801167647915782414960895479192975801215028204370081257371812663636320606099104398776677175305950077668323930517794046143479053574979783563911938625906370128453008418446517085524781090168299476043126709296457977663179613482515796911399188048033755223580358561692719960978995387154546993628395466106706543188799327065422919688096492379623412474448348397139055407801375453299268966048727765861112136815744714968071251571713772690139042830537463426733167560296483446309032352151458818276953435229291920940455894060147160243527527193750051713223762539604402093104511153978942697436096467359806910209367322080209288485026454050374665697475780009189856051425823785628609724606278816402797952739641954816905909265540516117969778097965958924906400922050655383067728775054697942299988001390641892013200314660475563769787419975968145781129845728628314575310665035691408959066562518203288667682002681985210642072243541272476934318279250864585903195170424202347831709299414744546069357050692148369405100760788016000400616512855585322581510221925333257605526429644625304509781851033474953702638090132793432296937314829058709353147635430877888433815877841106675550082876470989303714270109546042588317863952841831649948231392754388933492945456602634779144666934287285922898298320599502405597758855315906449598221787328571326540763661130743478456648596126765459802016132589278538122573626058063493418110691939902681390052639967286414528105584849533006379374766521984981202713767010072443649331084969340004519786408222813002797738626567512146679218304346984217124229729909834384604492070441212267934649152152362804258434964057192458557418794856540642040837556112278532826868457209947549521590078140591074921016847222530644730927047484646575416910129597193789321585785015167239430976781938802371645056005654171653719556107913509858646802715585105734756595780180346473705512020806125222601990274775721296265525014835484101926741588260956998500043528713684971843333035607854125216910267822774551359535592142962114421079455298948151588813122764487402719648627257939407600495106244371829531685571612021245852471484155800864111688014046798744262632741277147211511516315655663030729682302468474906583765207937536506983838719629687781489336891481030514317424227967391578729338747570348393192733577005748264617568329523965195538322841097360747713237796346951136276698807297615758326485955535674897865503898360221980597401654139772252372597441836730876116362320907973694767527391756450714397740450149658015524329227154286233300723496251617920183827186328348676840559379944780371481773031392976822021942840361599430096148673415136505710563486313274754838407471979502704279218094663297333148479409696174613513924211974146037846082329073115124972549540916935697957387072662142275847882451020956942630408731761760006193642085056532131905185558745599476540349563152128833244369385099607001268794676997743162111161785000350841098942926276701131364713534861232804131580029862012 j.val
  caps := ![cap_adv350B2Span11_25_0,cap_adv350B2Span11_25_1,cap_adv350B2Span11_25_2,cap_adv350B2Span11_25_3,cap_adv350B2Span11_25_4,cap_adv350B2Span11_25_5,cap_adv350B2Span11_25_6,cap_adv350B2Span11_25_7,cap_adv350B2Span11_25_8,cap_adv350B2Span11_25_9,cap_adv350B2Span11_25_10]
  extra := asRow 0 0

private def leaf_adv350B2Span11_25_0 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4222520218480542245839966888434489569720384321903460944425952800514337296498525703693853277509383718456138809728370709869056333493579811270732749317982976250697193834863615106957872122630778183984236058536292835901144097802272449848080237753925888 (-48633601345547253/10000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_1 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4182928257658965238953772339819599124685714862382694360060659885309804776139732632887907957147109241240591725674096461473859802232197475896222951995933006046927585893750759432707766529991789132568346209920894911082999746749536195993332781512179842 (-24088797286481463/5000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_2 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4202795033629240400828807512585659990920537394237759373419630064431669127559923914847787404381681688925447624708854991713583361181769379814771358726688191324662744883824162936412047009052777043062239620436042824526169899330610422227193736943501442 (-605080175753207991/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_3 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4203426437292784829639606073575812554433283433099489456498965022408158902649008196306175812858345161174173140016422663413240651346302033088480472438228293417814270525471933398878804615602135291262819082288537847221364952642772912314108444344701184 (-1210342170114742183461/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_4 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4197914854519244951282170934227056977085466424166018762473770445959473073275733380557122532939001911242445801595068004279663107102798416800566861511904295133539403195422433367302522922532906015856801678506648326679261381713148573578444025299337472 (-1208755140845926677/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_5 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4024284212712319550047515572328284246654402148609158585267240079013673410749820906610869940615585179478625951440959504262912964246404022471256816898991368768724544814733706965547925953167215575519099851785089581974280188956949991182235165515333762 (-1158759616613595891/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_6 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4121771260941238931965769113209065235439230683627142597765807217660593765853124612623918681647247014148823501156628718370989823398688716708618818275118359624706317964802107642261247847268936873014808210789163160927197760780787894257682113573232768 (-47473208347856901/10000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_7 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4050797774866400784349078070166511750214555292748320978297087823137663715607671733609321310491051722361231323539224262148960461508716339407669127596384899860086694142618195271772621252601511622214962981521450112999311751356710995915269032843927686 (-291598496730805677/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_8 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4191204852432982768456962231627530307171795969770973609637709780441625466969956326727233328513566458751661543575652142744709161631856459248782917088804295191636990692591717321581684033492222745698060119493493332181832123409942650187674201553240583 (-603411517370949519/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_9 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4183325056611584251267997922690073801465386349573182718286362771560050538772709673708799341001378315767893520358332234692819590150433549300044738933596057797603557342910299062702163644295542724559850854944704439819536189508848766038235611202978312 (-1204554113599097319/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_10 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3990953074645382803409617803264740295988462867565011746235145052594550828457178868414869041124053036527387309087963807155629619504548897856444342757393530847067781162256449060574260751060435194702098447410248123730107217479986095966575555889725961 (-1173095671875839517/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_11 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3676744591589758171145322145494856592041965221119311877662804410882660932829736245678191788787601194359064511359680691737397890584965303534617430582758400956290224214461130740091427166938219335909201941024014600258924599261874606174724293652251145 (-73181656914168513/15625000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_12 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4220898953283822808756361838064796114545734248844136405360765291104755718127238326535428048752961639670171081466742615641037534091209144932243799330290006311833606868042263735410228245988877336890759449528326033812745166373335428272395195044987399 (-1215373224119127093/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_13 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4022557223021135067094329295637312195957316794331302806812903124712611916879343229520388200473175970326322024602656275367714014747698909595409549111643096868037563865269336414126853776776715927893957850541690503660269035335541892627972544224166400 (-2403009915761828334753/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_14 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3094305642700793699061480208317842435054751273629477484367223068813926917639138484185742174754911784977412762537586597280583058921699609523058108963205914765600961202728570232512266421218796785400485950752937184152810079118220525288986979186180230 (-594200538977547447/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_15 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 4037007591705126510659007702032090730038757575590640982130068553952011247128620019191753036256634813261520336980320752012504426447241296002548087203479279579333000706643646171804619139066135841509062138009056400746647967896855198637360809495834759 (-1162423197784182699/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_16 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3390978133393611045396635386530371221935267231173131459133370365384883667645071463136000798286640735217949978370569830050597517494447910394418527149146719466366571694501304299789332609091816660104819852289233990293768301889586624410046309262287114 (-237577003900099557441/50000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_17 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3167648149278362927419281028396336127606672929481601360346140987192796751276500438006960683393573013130057126605881616007565872311371370999184076268370555045400016669743553998894544729231900256823096522967953631190040968546962112257208508265574532 (-297555793697751357/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_25_18 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 2379613608113266528403157131544859471324767962358308099859079369763210015816094692445840027617661741927749506836151190688975563412394360058093468986197235831100651189548620081286147800589088088369445680470543859753436018602785203360448102606438921 (-9351909951325322121/1953125000000000000:ℚ) true)

private def tree_adv350B2Span11_25 : ChartTree 117 11 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.split 0 true
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.split 1 false
                      (.leaf leaf_adv350B2Span11_25_0)
                      (.leaf leaf_adv350B2Span11_25_1))
                    (.leaf leaf_adv350B2Span11_25_2))
                  (.leaf leaf_adv350B2Span11_25_3))
                (.leaf leaf_adv350B2Span11_25_4))
              (.leaf leaf_adv350B2Span11_25_5))
            (.leaf leaf_adv350B2Span11_25_6))
          (.leaf leaf_adv350B2Span11_25_7))
        (.leaf leaf_adv350B2Span11_25_8))
      (.split 1 true
        (.leaf leaf_adv350B2Span11_25_9)
        (.split 2 true
          (.leaf leaf_adv350B2Span11_25_10)
          (.leaf leaf_adv350B2Span11_25_11))))
    (.split 1 false
      (.split 2 true
        (.leaf leaf_adv350B2Span11_25_12)
        (.split 1 true
          (.leaf leaf_adv350B2Span11_25_13)
          (.leaf leaf_adv350B2Span11_25_14)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B2Span11_25_15)
          (.leaf leaf_adv350B2Span11_25_16))
        (.split 1 true
          (.leaf leaf_adv350B2Span11_25_17)
          (.leaf leaf_adv350B2Span11_25_18))))

private theorem support_adv350B2Span11_25 : ∀ j, ((model_adv350B2Span11_25.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_25_0_valid : leaf_adv350B2Span11_25_0.Valid model_adv350B2Span11_25 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B2Span11_25_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_1_valid : leaf_adv350B2Span11_25_1.Valid model_adv350B2Span11_25 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_25_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_2_valid : leaf_adv350B2Span11_25_2.Valid model_adv350B2Span11_25 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B2Span11_25_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_3_valid : leaf_adv350B2Span11_25_3.Valid model_adv350B2Span11_25 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_25_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_4_valid : leaf_adv350B2Span11_25_4.Valid model_adv350B2Span11_25 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_adv350B2Span11_25_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_5_valid : leaf_adv350B2Span11_25_5.Valid model_adv350B2Span11_25 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350B2Span11_25_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_6_valid : leaf_adv350B2Span11_25_6.Valid model_adv350B2Span11_25 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B2Span11_25_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_7_valid : leaf_adv350B2Span11_25_7.Valid model_adv350B2Span11_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_25_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_8_valid : leaf_adv350B2Span11_25_8.Valid model_adv350B2Span11_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B2Span11_25_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_9_valid : leaf_adv350B2Span11_25_9.Valid model_adv350B2Span11_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B2Span11_25_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_10_valid : leaf_adv350B2Span11_25_10.Valid model_adv350B2Span11_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B2Span11_25_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_11_valid : leaf_adv350B2Span11_25_11.Valid model_adv350B2Span11_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B2Span11_25_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_12_valid : leaf_adv350B2Span11_25_12.Valid model_adv350B2Span11_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_adv350B2Span11_25_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_13_valid : leaf_adv350B2Span11_25_13.Valid model_adv350B2Span11_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv350B2Span11_25_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_14_valid : leaf_adv350B2Span11_25_14.Valid model_adv350B2Span11_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv350B2Span11_25_14 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_15_valid : leaf_adv350B2Span11_25_15.Valid model_adv350B2Span11_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_adv350B2Span11_25_15 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_16_valid : leaf_adv350B2Span11_25_16.Valid model_adv350B2Span11_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_25_16 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_17_valid : leaf_adv350B2Span11_25_17.Valid model_adv350B2Span11_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B2Span11_25_17 (by decide +kernel)
private theorem leaf_adv350B2Span11_25_18_valid : leaf_adv350B2Span11_25_18.Valid model_adv350B2Span11_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B2Span11_25_18 (by decide +kernel)

private theorem valid_adv350B2Span11_25 : tree_adv350B2Span11_25.Valid model_adv350B2Span11_25 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_25_0_valid,leaf_adv350B2Span11_25_1_valid⟩,leaf_adv350B2Span11_25_2_valid⟩,leaf_adv350B2Span11_25_3_valid⟩,leaf_adv350B2Span11_25_4_valid⟩,leaf_adv350B2Span11_25_5_valid⟩,leaf_adv350B2Span11_25_6_valid⟩,leaf_adv350B2Span11_25_7_valid⟩,leaf_adv350B2Span11_25_8_valid⟩,⟨leaf_adv350B2Span11_25_9_valid,⟨leaf_adv350B2Span11_25_10_valid,leaf_adv350B2Span11_25_11_valid⟩⟩⟩,⟨⟨leaf_adv350B2Span11_25_12_valid,⟨leaf_adv350B2Span11_25_13_valid,leaf_adv350B2Span11_25_14_valid⟩⟩,⟨⟨leaf_adv350B2Span11_25_15_valid,leaf_adv350B2Span11_25_16_valid⟩,⟨leaf_adv350B2Span11_25_17_valid,leaf_adv350B2Span11_25_18_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_25 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_25.orders model_adv350B2Span11_25.signs := by
    simpa only [model_adv350B2Span11_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_25.orders model_adv350B2Span11_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_25.orders model_adv350B2Span11_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_25.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_25_0_valid
    · exact cap_adv350B2Span11_25_1_valid
    · exact cap_adv350B2Span11_25_2_valid
    · exact cap_adv350B2Span11_25_3_valid
    · exact cap_adv350B2Span11_25_4_valid
    · exact cap_adv350B2Span11_25_5_valid
    · exact cap_adv350B2Span11_25_6_valid
    · exact cap_adv350B2Span11_25_7_valid
    · exact cap_adv350B2Span11_25_8_valid
    · exact cap_adv350B2Span11_25_9_valid
    · exact cap_adv350B2Span11_25_10_valid
  have hExtra : model_adv350B2Span11_25.extra.eval (chartPoint p X)≤model_adv350B2Span11_25.extra.bound := by
    simp only [model_adv350B2Span11_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_25.signs i (model_adv350B2Span11_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_25 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_25 valid_adv350B2Span11_25
private def cap_adv350B2Span11_26_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(376919/50000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_26_1_valid : cap_adv350B2Span11_26_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_26_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_26_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(8148761/100000000:ℚ),(4430399/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_26_5_valid : cap_adv350B2Span11_26_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_26_5) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_26_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_26_11_valid : cap_adv350B2Span11_26_11.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_26_11) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_26_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_26_12_valid : cap_adv350B2Span11_26_12.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_26_12) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_26 : ChartReplay 64 50 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 15005584664132520832035353613553135864550208763462310042740372285393897949340560608319047781052554796014827561542884332667926947223302250693836468497186034508449889319661687636927988823426980835346318988689477046015539292192668429119772196752553208495983509685707146249942246656105447664592716942799897562217248655154097623942563658216859464254741512075425742732384303897477327316537036375058806064355324871729584856306529726437177136864786148802557087441203119663979018837097463932173046769316132856835551865711702769445334007549982809580205485149540008000940436987843121154223221715747498700802638114301924578581193588601389891308599910550201720310053220130943370867258926596932885396176818134660991551219637276498397523599459389099265309991888432104773367597200139136574028480579331809476012251228953327458432932366503913032706740158259105672706682333595695295460124374902064128536222353168746752237456536607177232548506893866194483706053819862493170694387226380650242471560084395812069051457253849397112003152505293478152129143228866529864033182512551027954103254762663278768565310852573868335993669099098347996316767922713133476052885504239709265948708262373914113649440028913549609556237337973323005112246006574122038396940150898231646172774593759936322981643791113318403262364945673914247 j.val
  caps := ![cap_adv350B2Span11_25_0,cap_adv350B2Span11_26_1,cap_adv350B2Span11_25_1,cap_adv350B2Span11_25_2,cap_adv350B2Span11_25_4,cap_adv350B2Span11_26_5,cap_adv350B2Span11_25_5,cap_adv350B2Span11_25_6,cap_adv350B2Span11_25_10,cap_adv350B2Span11_25_7,cap_adv350B2Span11_25_8,cap_adv350B2Span11_26_11,cap_adv350B2Span11_26_12]
  extra := asRow 0 0

private def leaf_adv350B2Span11_26_0 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 4218897376842046944885120876264069191976504088776447024163830169962637040070457066561700475479010744474885819381176565287709694424297336365722824967574337099285812617218785767370132708190577357773970193364988157955319849948392181259601760416293120 (-607398445918168799217/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_26_1 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 4195168830731741875993371954108204358519622714974897186957779090746567702591513486872461522250268298952101043546085797549742461377312200792381446421708914992078029489784498796472339862424633106853383677365670326537072055801441253261858392028577922 (-48318577134971469/10000000000000000:ℚ) true)
private def leaf_adv350B2Span11_26_2 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 4060068034025575799475181115975239773146889152759277282694910110609376986610403828224812512827572404716095379953699797376039078522279079038168134883990407716966144416350934507160232238023903760651683840216531530887678050184684372361197422469222530 (-1169063272141009773/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_26_3 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 4189194862832371884584190994359836707015834678084879505375446031570655445115471480860066384890312193143061982111485175405129281522864886972940651098479498454196092722400019250774432851176017482250375327059440149479642697113706342483552268218986626 (-24124885605671421/5000000000000000:ℚ) true)
private def leaf_adv350B2Span11_26_4 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 3904968585735563914504313635582459758738042183502108770703120524816278078235875330178810197840724524869803841874718462929180804203383125603818120960916164939984113907705278274357384675880820743942236692581412909428962538624251110366733280033689730 (-140550457050838071/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_26_5 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 3995253006265060505293190494098169340427281405665880143419157773279761766639339986197428083407198721104494470149946146230848465076183126866235230043779138935690036494143544763176481269569832185254601316998785358586703381884942283582750218909630592 (-1150400305884617457/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_26_6 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 3983556918245818624174698430736304451750489609909706188322108215328999044162494591630930364661079565837570730535498077850107086745673967312060563610627747435786156933335750850688651312140428862017914188029779694997438924115976965893826439153254534 (-1147032544020367257/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_26_7 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 4171064792058685680613055662645803756069816932000760159223481899723071194789578275402846720169545459885037276851087382586647921099244567815359104850987811817315083053336819093792677882358526686572326312992634876949991287727058830207743911826567296 (-1201023885726325749/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_26_8 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 4221787804817112417726275787393001081939247288168723500119766952396704703553959899042616930156054407232503729723060999195754827353576361749316292971905830905553666174571501217393002884336193854437570323527707541525184891483873530624654348043321474 (-303907291920852027/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_26_9 : ReplayLeaf 50 13 := (decodeReplayLeaf 16 4075830568971618095310048424923668752261888998697593150696823914584879344350451583015421180789134844251441974012014665405745395971619614803567345817151835340086559732900137648606321465821184365990665529020927261746623534644684245478146616348283010 (-586800985117854117/125000000000000000:ℚ) true)

private def tree_adv350B2Span11_26 : ChartTree 50 13 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.split 0 true
              (.split 1 false
                (.split 2 true
                  (.split 2 false
                    (.leaf leaf_adv350B2Span11_26_0)
                    (.leaf leaf_adv350B2Span11_26_1))
                  (.leaf leaf_adv350B2Span11_26_2))
                (.leaf leaf_adv350B2Span11_26_3))
              (.leaf leaf_adv350B2Span11_26_4))
            (.leaf leaf_adv350B2Span11_26_5))
          (.leaf leaf_adv350B2Span11_26_6))
        (.leaf leaf_adv350B2Span11_26_7))
      (.leaf leaf_adv350B2Span11_26_8))
    (.leaf leaf_adv350B2Span11_26_9)

private theorem support_adv350B2Span11_26 : ∀ j, ((model_adv350B2Span11_26.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_26_0_valid : leaf_adv350B2Span11_26_0.Valid model_adv350B2Span11_26 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_26) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350B2Span11_26_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_26_1_valid : leaf_adv350B2Span11_26_1.Valid model_adv350B2Span11_26 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_26) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_26_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_26_2_valid : leaf_adv350B2Span11_26_2.Valid model_adv350B2Span11_26 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_26) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv350B2Span11_26_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_26_3_valid : leaf_adv350B2Span11_26_3.Valid model_adv350B2Span11_26 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_26) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv350B2Span11_26_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_26_4_valid : leaf_adv350B2Span11_26_4.Valid model_adv350B2Span11_26 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_26) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350B2Span11_26_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_26_5_valid : leaf_adv350B2Span11_26_5.Valid model_adv350B2Span11_26 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_26) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B2Span11_26_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_26_6_valid : leaf_adv350B2Span11_26_6.Valid model_adv350B2Span11_26 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_26) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B2Span11_26_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_26_7_valid : leaf_adv350B2Span11_26_7.Valid model_adv350B2Span11_26 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_26) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B2Span11_26_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_26_8_valid : leaf_adv350B2Span11_26_8.Valid model_adv350B2Span11_26 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_26) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_adv350B2Span11_26_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_26_9_valid : leaf_adv350B2Span11_26_9.Valid model_adv350B2Span11_26 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_26) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B2Span11_26_9 (by decide +kernel)

private theorem valid_adv350B2Span11_26 : tree_adv350B2Span11_26.Valid model_adv350B2Span11_26 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_26_0_valid,leaf_adv350B2Span11_26_1_valid⟩,leaf_adv350B2Span11_26_2_valid⟩,leaf_adv350B2Span11_26_3_valid⟩,leaf_adv350B2Span11_26_4_valid⟩,leaf_adv350B2Span11_26_5_valid⟩,leaf_adv350B2Span11_26_6_valid⟩,leaf_adv350B2Span11_26_7_valid⟩,leaf_adv350B2Span11_26_8_valid⟩,leaf_adv350B2Span11_26_9_valid⟩

theorem middlePrimal_replay_adv350B2Span11_26 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_26.orders model_adv350B2Span11_26.signs := by
    simpa only [model_adv350B2Span11_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_26.orders model_adv350B2Span11_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_26.orders model_adv350B2Span11_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_26.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_25_0_valid
    · exact cap_adv350B2Span11_26_1_valid
    · exact cap_adv350B2Span11_25_1_valid
    · exact cap_adv350B2Span11_25_2_valid
    · exact cap_adv350B2Span11_25_4_valid
    · exact cap_adv350B2Span11_26_5_valid
    · exact cap_adv350B2Span11_25_5_valid
    · exact cap_adv350B2Span11_25_6_valid
    · exact cap_adv350B2Span11_25_10_valid
    · exact cap_adv350B2Span11_25_7_valid
    · exact cap_adv350B2Span11_25_8_valid
    · exact cap_adv350B2Span11_26_11_valid
    · exact cap_adv350B2Span11_26_12_valid
  have hExtra : model_adv350B2Span11_26.extra.eval (chartPoint p X)≤model_adv350B2Span11_26.extra.bound := by
    simp only [model_adv350B2Span11_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_26.signs i (model_adv350B2Span11_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_26 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_26 valid_adv350B2Span11_26
private def model_adv350B2Span11_27 : ChartReplay 64 23 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 4625003992416850292466035367309359180836935191726862476034063465049140101401981371835899330185067947258283032745435666895096073632447529170388241467476703852806938274351327867206665272966188211010654246862457162610014889422622458047693619038685540863935796994587812755554237131017379305204527594278846723667765424623954322635936448469945267974940089921521921670836996928961798949200679626421759782280314994588943753876230967697446846569522561393484117309107927751837355333227834958023242885927821594539830915232726826960763689522186937981065393637898157404464830067535704705310827992193072138117 j.val
  caps := ![cap_adv350B2Span11_25_10,cap_adv350B2Span11_25_0,cap_adv350B2Span11_25_7,cap_adv350B2Span11_25_8,cap_adv350B2Span11_26_11,cap_adv350B2Span11_25_6,cap_adv350B2Span11_26_12]
  extra := asRow 0 0

private def leaf_adv350B2Span11_27_0 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 4223503255717695599726817317914800253701878124245915608501018225097924177995744553843601359092635900736139766210528269187384775294380831792624218778961841618539942390884078167637034474260513861005324928005417692873847906984302183107220808315224320 (-2432246227019299623/500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_27_1 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 4103011792117723677011480910787367652032382096202914952828816101910303570990518295617337186018381996960341090629908115028486492989210260245890960422281517366375278389417355946325663373907430916496532275642344940045109319813927456444578412974272640 (-1181428570331761683/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_27_2 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 4109599503861163181177764200410858540582829426210476029688073917298521497719449502211968889809575558847076297362763564545604355434423264289242452302776030977518987555210644369222097289867128304959756270394510563482201216305883440639016736013832322 (-591662728736054709/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_27_3 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 4152617026862975987813157666380537118551141561269877798339104010323489982293367681520697606642318400159644257768100910204775634948095374701008739435351296861425095882203659345274883288505721050821452216328402550828630212836029830876767647388106882 (-1214878150264508451831/250000000000000000000:ℚ) true)

private def tree_adv350B2Span11_27 : ChartTree 23 7 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv350B2Span11_27_0)
        (.leaf leaf_adv350B2Span11_27_1))
      (.leaf leaf_adv350B2Span11_27_2))
    (.leaf leaf_adv350B2Span11_27_3)

private theorem support_adv350B2Span11_27 : ∀ j, ((model_adv350B2Span11_27.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_27_0_valid : leaf_adv350B2Span11_27_0.Valid model_adv350B2Span11_27 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B2Span11_27_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_27_1_valid : leaf_adv350B2Span11_27_1.Valid model_adv350B2Span11_27 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_27_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_27_2_valid : leaf_adv350B2Span11_27_2.Valid model_adv350B2Span11_27 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_27) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv350B2Span11_27_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_27_3_valid : leaf_adv350B2Span11_27_3.Valid model_adv350B2Span11_27 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_27) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_27_3 (by decide +kernel)

private theorem valid_adv350B2Span11_27 : tree_adv350B2Span11_27.Valid model_adv350B2Span11_27 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B2Span11_27_0_valid,leaf_adv350B2Span11_27_1_valid⟩,leaf_adv350B2Span11_27_2_valid⟩,leaf_adv350B2Span11_27_3_valid⟩

theorem middlePrimal_replay_adv350B2Span11_27 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_27.orders model_adv350B2Span11_27.signs := by
    simpa only [model_adv350B2Span11_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_27.orders model_adv350B2Span11_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_27.orders model_adv350B2Span11_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_27.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_25_10_valid
    · exact cap_adv350B2Span11_25_0_valid
    · exact cap_adv350B2Span11_25_7_valid
    · exact cap_adv350B2Span11_25_8_valid
    · exact cap_adv350B2Span11_26_11_valid
    · exact cap_adv350B2Span11_25_6_valid
    · exact cap_adv350B2Span11_26_12_valid
  have hExtra : model_adv350B2Span11_27.extra.eval (chartPoint p X)≤model_adv350B2Span11_27.extra.bound := by
    simp only [model_adv350B2Span11_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_27.signs i (model_adv350B2Span11_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_27 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_27 valid_adv350B2Span11_27
private def model_adv350B2Span11_28 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 5098843751538791760281705013067401367388188196624862073382654638905040511423936466721533666019820596508594377602337788431662481282202764750427906268826832131575709320229890370734851312687254232229928562165214953592009663869101245082919699482751132098038200290123443263594771736985040125702572107429105599351197654413043483032816392268950237046495788296884530228037115978169397033749417367529077274616617653525984673625989921854009433180287364442606142934552025532293 j.val
  caps := ![cap_adv350B2Span11_25_10,cap_adv350B2Span11_25_0,cap_adv350B2Span11_25_8,cap_adv350B2Span11_26_12]
  extra := asRow 0 0

private def leaf_adv350B2Span11_28_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4207696545176034767000178890635138277860178734094967297623943282052293400792157769532767280257825175432765136193282543093227296119648324227513109605921017548266457599046951288208740052142791288682208008979843650485325245912990865779888539889926274 (-242314335681277179/50000000000000000:ℚ) true)
private def leaf_adv350B2Span11_28_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4044170263411814618291797276195019335631721174113164557777528841786694610830762710741179919088445904442475066002197370160448526390554267825426453877112649186715095135680028878844675612735858227686968097100390831156465252240463253118606929470197888 (-145560703954588677/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_28_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3897381192765819555575635566510250120900158139749698499673097319560632166346958511223919504699656886080492056722350536877757104013767456048383625212197135000494967676665316447688610152558263179554696474318711037983081691865042666477114945935081602 (-11222189384572269/2500000000000000:ℚ) true)

private def tree_adv350B2Span11_28 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B2Span11_28_0)
      (.leaf leaf_adv350B2Span11_28_1))
    (.leaf leaf_adv350B2Span11_28_2)

private theorem support_adv350B2Span11_28 : ∀ j, ((model_adv350B2Span11_28.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_28_0_valid : leaf_adv350B2Span11_28_0.Valid model_adv350B2Span11_28 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_28) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B2Span11_28_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_28_1_valid : leaf_adv350B2Span11_28_1.Valid model_adv350B2Span11_28 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_28) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_28_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_28_2_valid : leaf_adv350B2Span11_28_2.Valid model_adv350B2Span11_28 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_28) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_28_2 (by decide +kernel)

private theorem valid_adv350B2Span11_28 : tree_adv350B2Span11_28.Valid model_adv350B2Span11_28 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B2Span11_28_0_valid,leaf_adv350B2Span11_28_1_valid⟩,leaf_adv350B2Span11_28_2_valid⟩

theorem middlePrimal_replay_adv350B2Span11_28 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_28.orders model_adv350B2Span11_28.signs := by
    simpa only [model_adv350B2Span11_28,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_28.orders model_adv350B2Span11_28.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_28.orders model_adv350B2Span11_28.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_28.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_25_10_valid
    · exact cap_adv350B2Span11_25_0_valid
    · exact cap_adv350B2Span11_25_8_valid
    · exact cap_adv350B2Span11_26_12_valid
  have hExtra : model_adv350B2Span11_28.extra.eval (chartPoint p X)≤model_adv350B2Span11_28.extra.bound := by
    simp only [model_adv350B2Span11_28,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_28.signs i (model_adv350B2Span11_28.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_28 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_28,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_28 valid_adv350B2Span11_28
private def model_adv350B2Span11_29 : ChartReplay 64 29 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 1305421039719735168078022692386906000196094232559749300832904850580697305368555117690779072646890317315691837949688439098192554738199197632469967048051782582427619057741848266255174298195275159743991306465272128162279212772267746887242121577333649808907061082629100952242500145943342667199629409533900289910371085164515615248809750645245082464151806464397136363834578981729648662704962102320517596032837765931773914353540296829729998058991787847418811359703910375085889054877034207798146005614761514363006936019408833153858124755556944432754761064228349386656336192487570894535984272531012372462172467562695091750800493043443592729248653478643405172372606490397886039230220289403516887251533177877774170762565697083158588229300564382746444602239101666 j.val
  caps := ![cap_adv350B2Span11_25_10,cap_adv350B2Span11_25_0,cap_adv350B2Span11_25_8,cap_adv350B2Span11_26_11,cap_adv350B2Span11_26_12]
  extra := asRow 0 0

private def leaf_adv350B2Span11_29_0 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4221717009257625350833597306180724567648638988875929352054184496304672163861246465812320958745834175004349753993200604339830168822364036337040763086451355889765242612428343741505870017505112574554288739402957416135747736365129792401764152950874368 (-30390219458861066649/6250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_29_1 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4070013533833802904070764068345379614550632647371274188866142932013619635621594287476820720837005760968112133820869064860144956074230057630156906005935797492924790940090704902589299264654490144040435858734749957987175844690232526712888684872249600 (-1171927021471675624947/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_29_2 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4093374479601564092198475934096804981546351102889835971282470870322701752195488803145465222687277858688375937199728378900564450141010499127139916701738984647157986801058005692073809972652502631218798754887664036731368514662946560749528978256625798 (-1178653594841019783/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_29_3 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 3993943913540911906566446233312528484212148210917414040210585612960868899501696103322863973194636321820634041148854570792686150746499190310747660537180269671564843546200164149471686107759653638083999922084973476196169668778652994051866125252485250 (-287505850358490789/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_29_4 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4186178029099327040237660485889022325264713287147519911665293704256739489611832964403817158631225723056950158465322500625436271926167856825089127307238441634456777429535227514548961018019063498079232805588339919489301232848841034129428254870388866 (-75335975687685069/15625000000000000:ℚ) true)

private def tree_adv350B2Span11_29 : ChartTree 29 5 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B2Span11_29_0)
          (.leaf leaf_adv350B2Span11_29_1))
        (.leaf leaf_adv350B2Span11_29_2))
      (.leaf leaf_adv350B2Span11_29_3))
    (.leaf leaf_adv350B2Span11_29_4)

private theorem support_adv350B2Span11_29 : ∀ j, ((model_adv350B2Span11_29.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_29_0_valid : leaf_adv350B2Span11_29_0.Valid model_adv350B2Span11_29 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B2Span11_29_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_29_1_valid : leaf_adv350B2Span11_29_1.Valid model_adv350B2Span11_29 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_29_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_29_2_valid : leaf_adv350B2Span11_29_2.Valid model_adv350B2Span11_29 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_29) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B2Span11_29_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_29_3_valid : leaf_adv350B2Span11_29_3.Valid model_adv350B2Span11_29 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_29) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_29_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_29_4_valid : leaf_adv350B2Span11_29_4.Valid model_adv350B2Span11_29 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_29) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B2Span11_29_4 (by decide +kernel)

private theorem valid_adv350B2Span11_29 : tree_adv350B2Span11_29.Valid model_adv350B2Span11_29 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_29_0_valid,leaf_adv350B2Span11_29_1_valid⟩,leaf_adv350B2Span11_29_2_valid⟩,leaf_adv350B2Span11_29_3_valid⟩,leaf_adv350B2Span11_29_4_valid⟩

theorem middlePrimal_replay_adv350B2Span11_29 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_29.orders model_adv350B2Span11_29.signs := by
    simpa only [model_adv350B2Span11_29,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_29.orders model_adv350B2Span11_29.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_29.orders model_adv350B2Span11_29.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_29.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_25_10_valid
    · exact cap_adv350B2Span11_25_0_valid
    · exact cap_adv350B2Span11_25_8_valid
    · exact cap_adv350B2Span11_26_11_valid
    · exact cap_adv350B2Span11_26_12_valid
  have hExtra : model_adv350B2Span11_29.extra.eval (chartPoint p X)≤model_adv350B2Span11_29.extra.bound := by
    simp only [model_adv350B2Span11_29,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_29.signs i (model_adv350B2Span11_29.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_29 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_29,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_29 valid_adv350B2Span11_29
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![true,false,false]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_25 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_26 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_27 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_28 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_29 p ha hb X h

#print axioms solution
