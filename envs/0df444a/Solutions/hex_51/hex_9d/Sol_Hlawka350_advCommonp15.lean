-- Prove2me | solution 1 for Hlawka350.advCommonp15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:31:19.111349+00:00
-- url     : https://prove2.me/submissions/82c36351-e22b-404f-a804-dea15c357378

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerCommonN64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerCommonN64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerCommonN64[i.val]!⟩

theorem supportGridValidAdverse375BLowerCommonN64 : supportGridAdverse375BLowerCommonN64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩
private def cap_adv350Common_35_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_35_0_valid : cap_adv350Common_35_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_35_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_35_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_35_1_valid : cap_adv350Common_35_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_35_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_35_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_35_2_valid : cap_adv350Common_35_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_35_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_35_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_35_3_valid : cap_adv350Common_35_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_35_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_35_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_35_4_valid : cap_adv350Common_35_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_35_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_35_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_35_5_valid : cap_adv350Common_35_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_35_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_35_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_35_6_valid : cap_adv350Common_35_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_35_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_35_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_35_7_valid : cap_adv350Common_35_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_35_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_35_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_35_8_valid : cap_adv350Common_35_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_35_8) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_35_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_35_9_valid : cap_adv350Common_35_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_35_9) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_35 : ChartReplay 64 103 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 179998778231846421413188711491152186859455720840037759442306233368922479624598710996224202461457566045599439412593163152777464736916862378954212396750595410412163059863290872320725586405456833590300584298252552808414165552294939702293603554731256519527703841752655396419232231369347169972221775322508939536592597134519481374156051239288672504952201113232351535163487793154336432753494170495396648538138442834338384376265918984902233591973287428558405959004018460995199867520062101616172282185926399024522944024976190282460463487705020265630082567757977810470484988892096733035644207797392319130127661791016742986682264600624478809965446121780637919892436411370843837586249938222941802598962046450034449269296647711224814933610948529580724449136880743863354536844103493376024791414964969225051947729108908284847734183679355357623367254341548369031110621942126575901205779181230609075611982113781270918661677382350571751575632671272234691488278818832967146703828048460604013885411638435679788512512510532053899332369175133978389857340409851877042067352565682644813927176799139823745859581218858314164733124139452496367339612343512806782526767296896983767173311912511539881217856656494651998495092192380625884021253441564711551450168238827339221330434496875634209844898348470167368975888548083869016943600772057248245742373282633087882150921976982312967626787851963442137097170051419117497787154251719245617101046376315706903758347582277334588827590385876506988716745878272111286586146784082096398091788964573564579941564635652951431320173160916580992511908562416254902166538966958722131684472662222639423080184085100626736726818463322444426270398194871872842660632049550425801774202306785039294520474254071587593768032151102924739940721449257000729306032608989682932630793178211927531028963188130982142261907180975168522716620564365972473885335670896547765783389411435489645857078319461092765166556545732870733885771467389989232516252715017272547177347177687208983253633727647742644855189487528179716740411192133373698345769075807443209432774875921775172190895443079067279840123719689229096378274152833857843849935244957296142338630370437948084544424645164529478842524615739387042099433452003571410209350932320054392531983477144561447083052286519089173852165139463379802725456861314845803490033627368058998654602272915322518745259720810199804743721900316598062386273599292218268743880245394342050352299817246937620465127285271067035919015786529779676698013249275387356727679792840180963108700239392445105885502391490386999851743054993506517963837449473661784197650125104384502079233257452688978656605344584679944960968404434460550366548478949677163244291940203916833967 j.val
  caps := ![cap_adv350Common_35_0,cap_adv350Common_35_1,cap_adv350Common_35_2,cap_adv350Common_35_3,cap_adv350Common_35_4,cap_adv350Common_35_5,cap_adv350Common_35_6,cap_adv350Common_35_7,cap_adv350Common_35_8,cap_adv350Common_35_9]
  extra := asRow 0 0

private def leaf_adv350Common_35_0 : ReplayLeaf 103 10 := (decodeReplayLeaf 12 8015239771308119486480400162933686109195859981103081853978213083289479167870787860967331490218205688165573438347624209596662069603521656488077718260013825972912056920811596908019679488 (-2246309512117186018221/500000000000000000000:ℚ) true)
private def leaf_adv350Common_35_1 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 663839334876347423413866689137777449394327663472686112841936221764777396653843175418741171287071643890617861060719555622505317208186358932393856612318072648179944204320412045674881248817462965516028785186497826449469842359696197179811380905754753 (-1112925607422649641/250000000000000000:ℚ) true)
private def leaf_adv350Common_35_2 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 1941114482093741761562740609828757208970281908431385582562478585749846166692952226690838541147171920874814447240486110579725679184900853360566352765525640790037726694437321324434533594418099728583592434169185403511631199341255853818434512661610752 (-46304237016218661/10000000000000000:ℚ) true)
private def leaf_adv350Common_35_3 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 1410524346431242809526296973635790346838679698434526609884842409330987605501727065825661217059156023534364800625321497035419154631791701758230165998441358045448303929000109536648638244929047269675043143046018557006897882506500798043892096317882624 (-9208052909206918299/2000000000000000000:ℚ) true)
private def leaf_adv350Common_35_4 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 532618254645929708710333738243248763669012213457202683061709041587391043810691879946490577447006234018431229788591383160711631823249736632446835240764182705342776182944654830832083954591505259488198436486394333442904475708918052103400826861011073 (-2281978172987631322173/500000000000000000000:ℚ) true)
private def leaf_adv350Common_35_5 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 1813067324639512435270470114078861891007183477267028995933151966261527000008041166773407479742521868528240355311902381805665275239158511431625635544039164431473842712703072783483242998646050553730046440836786312230868652360993180059737140656963843 (-1158138009980002412319/250000000000000000000:ℚ) true)
private def leaf_adv350Common_35_6 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 1473979542045282967001120865021172932955418426021479654733677112090365395172797273414467735026946855010688709292027743487218740659271082511187194304049324122972870277612293371952791976888533098397297499869476611419050740186005605446552965691007106 (-143919305947029793233/31250000000000000000:ℚ) true)
private def leaf_adv350Common_35_7 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3196380284859534025877833330119369275662861852618035759664060084581054381292265887452736395075747599699844062118362699714533944024997361891521233946117456771825949499052692628538546931579016050954586617186320320975512438809711872583564959891423494 (-2285223701220281811/500000000000000000:ℚ) true)
private def leaf_adv350Common_35_8 : ReplayLeaf 103 10 := (decodeReplayLeaf 11 243747694538200032629253598669101725979311074311156110577407545713890324461773102841304599632817497406877693007038008499532108565439105739026176869885063362570385195267 (-72277902852418574247/15625000000000000000:ℚ) true)
private def leaf_adv350Common_35_9 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 605827348840978465254427481692031193031465200012583156177743631829626468088118418850360564657054396343086671012945122877220602895855919595836629590324000496431672372779296245984681578652842609583271786759900101387568606964971225278793111583846663 (-1153441955729434613721/250000000000000000000:ℚ) true)
private def leaf_adv350Common_35_10 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 2626634943320811859258138433256916010698899913905839183288189836053522990540223379373282298142345866682840392232022028315322600195118434122492121386016338600626656762255238011521701998218742435036146822727429684931813494624811371461594747633762568 (-115529981264398965951/25000000000000000000:ℚ) true)
private def leaf_adv350Common_35_11 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 1280298154791756390232803304043793923559981815648006796013597260252601414408673704621914409021343040772864018231699370401299966068234039390275229209955127407558524734301963585578301066364582822281095934272365293019257798357783017014317143130099974 (-2318041236190674855027/500000000000000000000:ℚ) true)
private def leaf_adv350Common_35_12 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 1023475229071848422140074693582462675227094421178347514530991947688497942579471801584183963196734278824151299937498120642600580340752163550252189144230040055200455151711269329736816490755115326160901386026346990162874679462132420637648976457335046 (-1134513521175708635409/250000000000000000000:ℚ) true)
private def leaf_adv350Common_35_13 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 1182369064090413531332439324438349710257911720364479481549556692090778590134473653828552216684478305716808385953521640653071434302326643286768306436391728587289163864771185363950744986918831578358612657393193973408448087308628007826332883671417088 (-1114724903160529228893/250000000000000000000:ℚ) true)
private def leaf_adv350Common_35_14 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 489888133484946709641806800697028431262792585756431704087021217992438668470131243464230610855501425340201326049767510169334934109216083729562146949520962461172790304787125723257745169038025563997183043340001006847380362635919415707693716255899907 (-1142967816740307237/250000000000000000:ℚ) true)
private def leaf_adv350Common_35_15 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 3195302228416711854356228937732086414713853773458505657532236283679086035004782129935792472372579852244120569000433798966885708586042479402462743863984997564393053574320369607774035445328398693467087274880750039072531464726581928125815717757026560 (-142818455680470567/31250000000000000:ℚ) true)
private def leaf_adv350Common_35_16 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 297693166464393280727621042295379674658017611878168103854045232822458054955403647654130111640554208329750100801629320613213994160699656582234712022116056769021004965090016656339815210279619040857028729909930716905454606787963597708080950875455747 (-1153620915698833619691/250000000000000000000:ℚ) true)
private def leaf_adv350Common_35_17 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 2767629275002252477941732304813409763768868489689865194135047592094597604368409399979007754285444083298840474227125819494185444058990726180910764313092618942657204800930954439486558377236568953785031068800569091077015563074926600435959717927182595 (-1156048461076922795361/250000000000000000000:ℚ) true)
private def leaf_adv350Common_35_18 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 967505322456549888543518581513248321657552763568611392560627016858367265800886262685455823388744518558700107549113651665419223210718762893515754786606097287711719705860322922161988582090424997606564942128023357936366055843051180484756871299883267 (-2319601557488262425229/500000000000000000000:ℚ) true)
private def leaf_adv350Common_35_19 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 1002930321243135619154536041851824539543803574963006113319021369322735609359725351192424300059426905501104909546025585416500636366871850800718982684599384999116120450862041168548485326920743764968922558593308393266957791689610113867047219677401217 (-56746284317503903827/12500000000000000000:ℚ) true)
private def leaf_adv350Common_35_20 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 455352090419375823790104390595098593461844826532702281039525540831373435490186194330606092505752901372718239805189321698072892223970373025620412495300145365472866546389407518282433010748384134170683124655740037183858242770085813459119058239717641 (-2292070829399671857/500000000000000000:ℚ) true)
private def leaf_adv350Common_35_21 : ReplayLeaf 103 10 := (decodeReplayLeaf 16 1491464221953274562766153748604309033805739216831669294093635657919493283023911549769060259091634567101938422289611461513841979223673589533228638572731192990626727247321070379109130072179304002458169543514867675020769253873882130250695662168649857 (-1131152463973219134303/250000000000000000000:ℚ) true)
private def leaf_adv350Common_35_22 : ReplayLeaf 103 10 := (decodeReplayLeaf 12 11292073898387899727705382015220058264572069953101751175110172557204233839232945075185280619918834787832919313235944777628773428264803359532352562632525006711517179644539590375592292614 (-1153145472616947258501/250000000000000000000:ℚ) true)

private def tree_adv350Common_35 : ChartTree 103 10 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350Common_35_0)
          (.leaf leaf_adv350Common_35_1))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_adv350Common_35_2)
            (.leaf leaf_adv350Common_35_3))
          (.leaf leaf_adv350Common_35_4)))
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.leaf leaf_adv350Common_35_5)
            (.leaf leaf_adv350Common_35_6))
          (.leaf leaf_adv350Common_35_7))
        (.split 0 true
          (.leaf leaf_adv350Common_35_8)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_35_9)
                (.leaf leaf_adv350Common_35_10))
              (.leaf leaf_adv350Common_35_11))
            (.leaf leaf_adv350Common_35_12)))))
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_35_13)
          (.leaf leaf_adv350Common_35_14))
        (.split 0 false
          (.leaf leaf_adv350Common_35_15)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_adv350Common_35_16)
                (.leaf leaf_adv350Common_35_17))
              (.leaf leaf_adv350Common_35_18))
            (.leaf leaf_adv350Common_35_19))))
      (.split 1 false
        (.leaf leaf_adv350Common_35_20)
        (.split 0 false
          (.leaf leaf_adv350Common_35_21)
          (.leaf leaf_adv350Common_35_22))))

private theorem support_adv350Common_35 : ∀ j, ((model_adv350Common_35.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_35_0_valid : leaf_adv350Common_35_0.Valid model_adv350Common_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv350Common_35_0 (by decide +kernel)
private theorem leaf_adv350Common_35_1_valid : leaf_adv350Common_35_1.Valid model_adv350Common_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350Common_35_1 (by decide +kernel)
private theorem leaf_adv350Common_35_2_valid : leaf_adv350Common_35_2.Valid model_adv350Common_35 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_adv350Common_35_2 (by decide +kernel)
private theorem leaf_adv350Common_35_3_valid : leaf_adv350Common_35_3.Valid model_adv350Common_35 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_adv350Common_35_3 (by decide +kernel)
private theorem leaf_adv350Common_35_4_valid : leaf_adv350Common_35_4.Valid model_adv350Common_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_adv350Common_35_4 (by decide +kernel)
private theorem leaf_adv350Common_35_5_valid : leaf_adv350Common_35_5.Valid model_adv350Common_35 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_adv350Common_35_5 (by decide +kernel)
private theorem leaf_adv350Common_35_6_valid : leaf_adv350Common_35_6.Valid model_adv350Common_35 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_adv350Common_35_6 (by decide +kernel)
private theorem leaf_adv350Common_35_7_valid : leaf_adv350Common_35_7.Valid model_adv350Common_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv350Common_35_7 (by decide +kernel)
private theorem leaf_adv350Common_35_8_valid : leaf_adv350Common_35_8.Valid model_adv350Common_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv350Common_35_8 (by decide +kernel)
private theorem leaf_adv350Common_35_9_valid : leaf_adv350Common_35_9.Valid model_adv350Common_35 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_35_9 (by decide +kernel)
private theorem leaf_adv350Common_35_10_valid : leaf_adv350Common_35_10.Valid model_adv350Common_35 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_35_10 (by decide +kernel)
private theorem leaf_adv350Common_35_11_valid : leaf_adv350Common_35_11.Valid model_adv350Common_35 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_35_11 (by decide +kernel)
private theorem leaf_adv350Common_35_12_valid : leaf_adv350Common_35_12.Valid model_adv350Common_35 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true true) leaf_adv350Common_35_12 (by decide +kernel)
private theorem leaf_adv350Common_35_13_valid : leaf_adv350Common_35_13.Valid model_adv350Common_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_35_13 (by decide +kernel)
private theorem leaf_adv350Common_35_14_valid : leaf_adv350Common_35_14.Valid model_adv350Common_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350Common_35_14 (by decide +kernel)
private theorem leaf_adv350Common_35_15_valid : leaf_adv350Common_35_15.Valid model_adv350Common_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_35_15 (by decide +kernel)
private theorem leaf_adv350Common_35_16_valid : leaf_adv350Common_35_16.Valid model_adv350Common_35 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350Common_35_16 (by decide +kernel)
private theorem leaf_adv350Common_35_17_valid : leaf_adv350Common_35_17.Valid model_adv350Common_35 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350Common_35_17 (by decide +kernel)
private theorem leaf_adv350Common_35_18_valid : leaf_adv350Common_35_18.Valid model_adv350Common_35 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_35_18 (by decide +kernel)
private theorem leaf_adv350Common_35_19_valid : leaf_adv350Common_35_19.Valid model_adv350Common_35 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_adv350Common_35_19 (by decide +kernel)
private theorem leaf_adv350Common_35_20_valid : leaf_adv350Common_35_20.Valid model_adv350Common_35 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_adv350Common_35_20 (by decide +kernel)
private theorem leaf_adv350Common_35_21_valid : leaf_adv350Common_35_21.Valid model_adv350Common_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_adv350Common_35_21 (by decide +kernel)
private theorem leaf_adv350Common_35_22_valid : leaf_adv350Common_35_22.Valid model_adv350Common_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_adv350Common_35_22 (by decide +kernel)

private theorem valid_adv350Common_35 : tree_adv350Common_35.Valid model_adv350Common_35 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_35_0_valid,leaf_adv350Common_35_1_valid⟩,⟨⟨leaf_adv350Common_35_2_valid,leaf_adv350Common_35_3_valid⟩,leaf_adv350Common_35_4_valid⟩⟩,⟨⟨⟨leaf_adv350Common_35_5_valid,leaf_adv350Common_35_6_valid⟩,leaf_adv350Common_35_7_valid⟩,⟨leaf_adv350Common_35_8_valid,⟨⟨⟨leaf_adv350Common_35_9_valid,leaf_adv350Common_35_10_valid⟩,leaf_adv350Common_35_11_valid⟩,leaf_adv350Common_35_12_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv350Common_35_13_valid,leaf_adv350Common_35_14_valid⟩,⟨leaf_adv350Common_35_15_valid,⟨⟨⟨leaf_adv350Common_35_16_valid,leaf_adv350Common_35_17_valid⟩,leaf_adv350Common_35_18_valid⟩,leaf_adv350Common_35_19_valid⟩⟩⟩,⟨leaf_adv350Common_35_20_valid,⟨leaf_adv350Common_35_21_valid,leaf_adv350Common_35_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_35 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_35.orders model_adv350Common_35.signs := by
    simpa only [model_adv350Common_35,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_35.orders model_adv350Common_35.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_35.orders model_adv350Common_35.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_35.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_35_0_valid
    · exact cap_adv350Common_35_1_valid
    · exact cap_adv350Common_35_2_valid
    · exact cap_adv350Common_35_3_valid
    · exact cap_adv350Common_35_4_valid
    · exact cap_adv350Common_35_5_valid
    · exact cap_adv350Common_35_6_valid
    · exact cap_adv350Common_35_7_valid
    · exact cap_adv350Common_35_8_valid
    · exact cap_adv350Common_35_9_valid
  have hExtra : model_adv350Common_35.extra.eval (chartPoint p X)≤model_adv350Common_35.extra.bound := by
    simp only [model_adv350Common_35,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_35.signs i (model_adv350Common_35.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_35 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_35,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_35 valid_adv350Common_35
private def model_adv350Common_36 : ChartReplay 64 88 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 9467959837639244920013479766216027586833997255613401157336877389997888879926489818539995961190679957131811204314032565243918819095781013621456556307177277018738221238118948917351299013605042319068631937424108293785777503996424591631117511178994637863910487504096691804649880784351780241664635624943228400653899742551818856476285357920066344121062842202099612974056918079432141991934620231896019667108746000679748723327406065534835619028557003769449916796933254174231844466126581989244294131301021504034650838328621118229942486050530862989916357258132468340247850636170408154665453716401042151255027865826270266593290062573676957547675240886331226174141127323608779876691411583597394584266174675668576065489290705907469526869796221085228555863329346049178529537585092441257118147526279892260376787897544399501865065318030032855979305392190196826988865363229777072903911751341968760486376304466429236001469145457984579216303389937210924923243115832020291249021939127879713792049883712789628553177724315703147185985122960090161338409039181926216437741437285262956155365093115377400905998350291814598537567442049573440655050066371841545506097908611177051535564039760338216651927399687337469203757212691658182589890428453707292876432142828111169545502178977138349021096525384238560781552822977043693523596055051978227577653938024856906276534821271214506866593189384067386102549305188945823629240740854044845755612734296361347034383294333899449801334944067888514786783749773685779347667583401328429028154630302931231389373516569881978770591201234310494568627589602325584537416422614172892880362131103489313175637909789255145974383836054482863366051121466237593209075767631175074501146486883660699895415001064231085624338166468182820421261955301112362818034336430799720276328458187404791687849324670808140422622451829617679536986658180434233209361213213213651218825596869704677864479200230299228921047092887311346787596217029100754214366530828282675503704522803125232589157678288458309616005334158935189761305807597386449254952313405054450143852293867307342659989803463328455807084017807118276446337097150200711221174455289437209806858542678357399578686833550530686869127557823583398682269105029529799838822166395128287034665794850199245248955685397335819673285227174044676053782413531 j.val
  caps := ![cap_adv350Common_35_0,cap_adv350Common_35_2,cap_adv350Common_35_1,cap_adv350Common_35_3,cap_adv350Common_35_6,cap_adv350Common_35_7,cap_adv350Common_35_8,cap_adv350Common_35_9]
  extra := asRow 0 0

private def leaf_adv350Common_36_0 : ReplayLeaf 88 8 := (decodeReplayLeaf 11 99912668380771083771256776739221340061269779183734864365247083290158501009596744646634908910060233297780084714574047883788223330767035415287957950364387367947577950464 (-1123548884425172302287/250000000000000000000:ℚ) true)
private def leaf_adv350Common_36_1 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 697027266914564879730363721750584444478500889962871348031654217764942140899682799295369081092790521710469190417933104812992191420129217368420875675320248281906195929409073629074652635772683394647916799572494149318880240730948143341604731029958912 (-445659443721558696723/100000000000000000000:ℚ) true)
private def leaf_adv350Common_36_2 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 2776500833782816305461930648435791562208384299525036794541807039818657494392843436526038276314044845225836955031040913275648308049027759799444818933872035390876098624097909349292092778537507547078466469485173370865054651472007073658647044433215747 (-576067459265130268521/125000000000000000000:ℚ) true)
private def leaf_adv350Common_36_3 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 1211836556638260905585532458197721491880393956380334176582068270994569187711882328552411276859917872416721120292451160614454796339226998039274746642556724644508503166287208179238679143728181981994419401749269665524927636010586729892194946854781187 (-569866794744232360047/125000000000000000000:ℚ) true)
private def leaf_adv350Common_36_4 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 2683892063237901630415657851227269927465158885175760873892828368937602190666966643558917270128449133143521628957664013025089053023962998639278349694891677172977543828789611473104515688976372457307039342283420374906962679061947189937313515423498496 (-1151349513852412421193/250000000000000000000:ℚ) true)
private def leaf_adv350Common_36_5 : ReplayLeaf 88 8 := (decodeReplayLeaf 11 1863828441918853010698452003986380483724292299324926192943837025075955472639798767382195538126065181663866727862730569604514055625460562184630405626255738929291950391555 (-57840139975903411839/12500000000000000000:ℚ) true)
private def leaf_adv350Common_36_6 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3435836054425829434641623986796302312959289761770333613576270946408957724264922762827404464364280703294902972804665449000066007495962294135046305266074803773432576706198303243312674423833256795830478569997753321708870569071358882728142512495472769 (-576909864667470519/125000000000000000:ℚ) true)
private def leaf_adv350Common_36_7 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 336938546817049453561941454833040899168970680343478282809762518409353032417982842943083527130555391811702882778450308083119531807195218341809446313843467383572885510406526767899509840111073948007669279212369357333110319368321393482986347315515651 (-231273296524283734683/50000000000000000000:ℚ) true)
private def leaf_adv350Common_36_8 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 1693348907915920894853283822347980463759565741487500795984844010057925432390569850980914036107793561591407889654602411363885790305944139514228678058124861641825507081018607541553817344187083335142296793142698443449551877462103415488871052804346115 (-1158445203079628658849/250000000000000000000:ℚ) true)
private def leaf_adv350Common_36_9 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 1457996467731258553862997388294317182260343523656343773379250451446530755859427871171318965793879697389677199589334206512460237622000813863716176334263003892686882065768392618848439526898752731815661589568658086762404951629330159275117433644884227 (-289192423794002461587/62500000000000000000:ℚ) true)
private def leaf_adv350Common_36_10 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 369599757808931955521097172063845717716551484107960011383472020174312267571773974103773717826541955507058742747492148137166673481480002975122001854089731467304213980795723014850209816440689146395862132888543471783970770444421727723620458841530499 (-1072470719731673637/250000000000000000:ℚ) true)
private def leaf_adv350Common_36_11 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 1468850562646760857139271018141192965584165025541126510761046232996721486860700832067784535244076013958417221492711181165718892183245886163377074499796532283415041529337764568689952255593725647648984852513793996498598643934688144605566855949119617 (-446665650326738190591/100000000000000000000:ℚ) true)
private def leaf_adv350Common_36_12 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 534340946593436697282802276979083731587844766583925337709522646817487797994935807135345690442701443809689962753993574648708220192207335536750905311493007983140663442656708405379908963584046096182857270254563505671725835347570267943250825148817537 (-285657958605459757809/62500000000000000000:ℚ) true)
private def leaf_adv350Common_36_13 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3001701534556595318047469049939061145984811560262203591683940846611417724137610120354071687972593253659201242775827550575669979742876039885327208342256619959919334160673024200803155450191935611592030499812368718669990210766082045263839497997615364 (-1151704629934062476319/250000000000000000000:ℚ) true)
private def leaf_adv350Common_36_14 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 332736447471628974579330597457026359608967519093414763964423323309970558057476306861466138939871267569041046425739762141429462162369715120783233888362417496322823116780928013376827317901779791130637941725317689484343418088001376499397459292901637 (-578163169954728588327/125000000000000000000:ℚ) true)
private def leaf_adv350Common_36_15 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 1576701632777297584475296443344274335627237958030528603963222376826198892677325396856627465674237968917394265321188456985656347166659802730699589742272050026423687910713643880154569720574384434710860546156606874838291259018586975458744119063576838 (-144798567337282241607/31250000000000000000:ℚ) true)
private def leaf_adv350Common_36_16 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 1541858288015324033255754450041829127618384840281502214889046229578503814502651311607271208892946924212540279701324151839215087563404487277569474695618199685227830728987284253120446549745179282927883452127874833064306360154424940090938323815727364 (-1155303103016863220049/250000000000000000000:ℚ) true)
private def leaf_adv350Common_36_17 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 375537260004372813581284461825994389033549940681037850243159019337302971068256464175621319225512094953510286207527437122932016846703836967974054012891546560073164268450943417573082986063508469316119956319955159771148347312590590179311684229443844 (-2144749498366949684067/500000000000000000000:ℚ) true)
private def leaf_adv350Common_36_18 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 483869781614508506697330037706808743597795802672360928912526316686390746576274006196003640385656552741449312871358131428580749903054447366266047942288933680929885612124984767544451223399753154660190884469229955837405481460062736745477322370134145 (-2318101304284811221329/500000000000000000000:ℚ) true)
private def leaf_adv350Common_36_19 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 1526185667076398006424754133647920950064543708089333196472138086856639787589720792004448405768125408563865563663163138026426402044953195161729469661140869082125103364060245435970172645133146962057553836943832838788952904598455925750219012586963204 (-2280889584175517473641/500000000000000000000:ℚ) true)
private def leaf_adv350Common_36_20 : ReplayLeaf 88 8 := (decodeReplayLeaf 11 790663112959689287198021632066954326684199966652097868245158643560293496406396995603631511091616262024973656563390499088574969747825399178148875177797311138050023194884 (-2315212562714506217817/500000000000000000000:ℚ) true)

private def tree_adv350Common_36 : ChartTree 88 8 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv350Common_36_0)
          (.leaf leaf_adv350Common_36_1))
        (.split 1 true
          (.leaf leaf_adv350Common_36_2)
          (.leaf leaf_adv350Common_36_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_36_4)
          (.leaf leaf_adv350Common_36_5))
        (.split 0 false
          (.leaf leaf_adv350Common_36_6)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_adv350Common_36_7)
                (.leaf leaf_adv350Common_36_8))
              (.leaf leaf_adv350Common_36_9))
            (.leaf leaf_adv350Common_36_10)))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_36_11)
          (.leaf leaf_adv350Common_36_12))
        (.split 1 false
          (.leaf leaf_adv350Common_36_13)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_36_14)
                (.leaf leaf_adv350Common_36_15))
              (.leaf leaf_adv350Common_36_16))
            (.leaf leaf_adv350Common_36_17))))
      (.split 0 false
        (.leaf leaf_adv350Common_36_18)
        (.split 1 false
          (.leaf leaf_adv350Common_36_19)
          (.leaf leaf_adv350Common_36_20))))

private theorem support_adv350Common_36 : ∀ j, ((model_adv350Common_36.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_36_0_valid : leaf_adv350Common_36_0.Valid model_adv350Common_36 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv350Common_36_0 (by decide +kernel)
private theorem leaf_adv350Common_36_1_valid : leaf_adv350Common_36_1.Valid model_adv350Common_36 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv350Common_36_1 (by decide +kernel)
private theorem leaf_adv350Common_36_2_valid : leaf_adv350Common_36_2.Valid model_adv350Common_36 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_36_2 (by decide +kernel)
private theorem leaf_adv350Common_36_3_valid : leaf_adv350Common_36_3.Valid model_adv350Common_36 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_36_3 (by decide +kernel)
private theorem leaf_adv350Common_36_4_valid : leaf_adv350Common_36_4.Valid model_adv350Common_36 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_adv350Common_36_4 (by decide +kernel)
private theorem leaf_adv350Common_36_5_valid : leaf_adv350Common_36_5.Valid model_adv350Common_36 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_adv350Common_36_5 (by decide +kernel)
private theorem leaf_adv350Common_36_6_valid : leaf_adv350Common_36_6.Valid model_adv350Common_36 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv350Common_36_6 (by decide +kernel)
private theorem leaf_adv350Common_36_7_valid : leaf_adv350Common_36_7.Valid model_adv350Common_36 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350Common_36_7 (by decide +kernel)
private theorem leaf_adv350Common_36_8_valid : leaf_adv350Common_36_8.Valid model_adv350Common_36 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350Common_36_8 (by decide +kernel)
private theorem leaf_adv350Common_36_9_valid : leaf_adv350Common_36_9.Valid model_adv350Common_36 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_36_9 (by decide +kernel)
private theorem leaf_adv350Common_36_10_valid : leaf_adv350Common_36_10.Valid model_adv350Common_36 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_adv350Common_36_10 (by decide +kernel)
private theorem leaf_adv350Common_36_11_valid : leaf_adv350Common_36_11.Valid model_adv350Common_36 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_36_11 (by decide +kernel)
private theorem leaf_adv350Common_36_12_valid : leaf_adv350Common_36_12.Valid model_adv350Common_36 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_36_12 (by decide +kernel)
private theorem leaf_adv350Common_36_13_valid : leaf_adv350Common_36_13.Valid model_adv350Common_36 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv350Common_36_13 (by decide +kernel)
private theorem leaf_adv350Common_36_14_valid : leaf_adv350Common_36_14.Valid model_adv350Common_36 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_36_14 (by decide +kernel)
private theorem leaf_adv350Common_36_15_valid : leaf_adv350Common_36_15.Valid model_adv350Common_36 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_36_15 (by decide +kernel)
private theorem leaf_adv350Common_36_16_valid : leaf_adv350Common_36_16.Valid model_adv350Common_36 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_36_16 (by decide +kernel)
private theorem leaf_adv350Common_36_17_valid : leaf_adv350Common_36_17.Valid model_adv350Common_36 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv350Common_36_17 (by decide +kernel)
private theorem leaf_adv350Common_36_18_valid : leaf_adv350Common_36_18.Valid model_adv350Common_36 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_adv350Common_36_18 (by decide +kernel)
private theorem leaf_adv350Common_36_19_valid : leaf_adv350Common_36_19.Valid model_adv350Common_36 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv350Common_36_19 (by decide +kernel)
private theorem leaf_adv350Common_36_20_valid : leaf_adv350Common_36_20.Valid model_adv350Common_36 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv350Common_36_20 (by decide +kernel)

private theorem valid_adv350Common_36 : tree_adv350Common_36.Valid model_adv350Common_36 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_36_0_valid,leaf_adv350Common_36_1_valid⟩,⟨leaf_adv350Common_36_2_valid,leaf_adv350Common_36_3_valid⟩⟩,⟨⟨leaf_adv350Common_36_4_valid,leaf_adv350Common_36_5_valid⟩,⟨leaf_adv350Common_36_6_valid,⟨⟨⟨leaf_adv350Common_36_7_valid,leaf_adv350Common_36_8_valid⟩,leaf_adv350Common_36_9_valid⟩,leaf_adv350Common_36_10_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv350Common_36_11_valid,leaf_adv350Common_36_12_valid⟩,⟨leaf_adv350Common_36_13_valid,⟨⟨⟨leaf_adv350Common_36_14_valid,leaf_adv350Common_36_15_valid⟩,leaf_adv350Common_36_16_valid⟩,leaf_adv350Common_36_17_valid⟩⟩⟩,⟨leaf_adv350Common_36_18_valid,⟨leaf_adv350Common_36_19_valid,leaf_adv350Common_36_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_36 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_36.orders model_adv350Common_36.signs := by
    simpa only [model_adv350Common_36,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_36.orders model_adv350Common_36.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_36.orders model_adv350Common_36.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_36.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_35_0_valid
    · exact cap_adv350Common_35_2_valid
    · exact cap_adv350Common_35_1_valid
    · exact cap_adv350Common_35_3_valid
    · exact cap_adv350Common_35_6_valid
    · exact cap_adv350Common_35_7_valid
    · exact cap_adv350Common_35_8_valid
    · exact cap_adv350Common_35_9_valid
  have hExtra : model_adv350Common_36.extra.eval (chartPoint p X)≤model_adv350Common_36.extra.bound := by
    simp only [model_adv350Common_36,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_36.signs i (model_adv350Common_36.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_36 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_36,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_36 valid_adv350Common_36
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![false,false,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_35 p ha hb X h
  · exact middlePrimal_replay_adv350Common_36 p ha hb X h

#print axioms solution
