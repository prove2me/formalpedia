-- Prove2me | solution 1 for Hlawka350.advCommonp32
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:34:01.921163+00:00
-- url     : https://prove2.me/submissions/41549e5c-fe24-4f15-b96d-4d144a2a2f29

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
private def cap_adv350Common_109_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_109_0_valid : cap_adv350Common_109_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_109_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_109_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_109_1_valid : cap_adv350Common_109_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_109_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_109_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_109_2_valid : cap_adv350Common_109_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_109_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_109_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_109_3_valid : cap_adv350Common_109_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_109_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_109_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_109_4_valid : cap_adv350Common_109_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_109_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_109_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_109_5_valid : cap_adv350Common_109_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_109_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_109_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_109_6_valid : cap_adv350Common_109_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_109_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_109_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_109_7_valid : cap_adv350Common_109_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_109_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_109_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_109_8_valid : cap_adv350Common_109_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_109_8) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_109_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(746249/2000000:ℚ),(26085389/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_109_9_valid : cap_adv350Common_109_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_109_9) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_109_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(33210593/100000000:ℚ),(48539511/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_109_10_valid : cap_adv350Common_109_10.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_109_10) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_109 : ChartReplay 64 80 11 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 8400983137351513043904969147466761947006271956716519506513542317358744905896373449605463467618028954971366056394147951565416621430697331343098097562800539881483948403183844993610915442235192732726385825707028783885353924591299082618389462690373165705252646322387155107515820124624572911973850504172970562027861331650882746437520477956952615272953508325148248929813685537992721054431629411364152601550529726678644577082206914772583396260675600819980645755618417846011030032580772085107435020978989318928588789900887687788677438541174720733595279927030244626471822423111426251766697277929903464771867873344226429015911221293789139442220635480084763586889561304272300860887347016772012761388547288888119094096511941270964320428972169078219375084708722198337459529893793783319080570171157072756809825016991086065713205802703305325200504863184068252825195060896812404797935934233833595553982825488016715723291218217381882353243332393106223477609935903918817265149083188675489246299130555151195475969993117489632142438082381384581828529075062181348783169738250914106405949110590814688576554297929069281992475518551381907837863855374423594188533871176753505794660185766705886642947965188487882396627567320571998866086997450322614005955807532753235540670009643317130608237888301653458690534712346731894789271569196947727312773531657035056775920346681985450280407265288366387614166972553989273070681178805046629431106708405246199670920236031566038382579088518241413970586356766508750168044250015941620175631284408568969917911396216557411494501692104714086468438460942000658163480262527001272932920874834146609109499969322701732768339550346510581024271231183257764098755925512443302996541559533185134516695470553416362542949550882799142330302752361531832723917332937762265415825297395154680902210645883192870242790385040434416819127704895622423710236015385759281539791699775701965945273538688511023253379119114622638934474696229678611473961983259395171825101447739130553256635977542330160917303409867350893831095914565221631156552198115618634944625293079165004734955836589586165733 j.val
  caps := ![cap_adv350Common_109_0,cap_adv350Common_109_1,cap_adv350Common_109_2,cap_adv350Common_109_3,cap_adv350Common_109_4,cap_adv350Common_109_5,cap_adv350Common_109_6,cap_adv350Common_109_7,cap_adv350Common_109_8,cap_adv350Common_109_9,cap_adv350Common_109_10]
  extra := asRow 0 0

private def leaf_adv350Common_109_0 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3890897225950059041609002225915129916361328102537072519695223526253571344484713425397519612896636835870969667088297398295719883283222729590686444068848681497168870882453038571169485393489400623464498724112455084776728151881059588231572623356067969 (-11203519365072273/2500000000000000:ℚ) true)
private def leaf_adv350Common_109_1 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 2732700678633876480143013640110740673372565088710164461358350721189033911379395825940769107291885192059059180534608331446274519825788080709936536521938467704745862883941023328339014152240023986988599797067851412884889378561134847499117976995975301 (-2274745768846496152641/500000000000000000000:ℚ) true)
private def leaf_adv350Common_109_2 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 3780954899793011091467270295638919791472978480761676833473718903639826343117007397173754723688324523085542114155509640822550022702204002651562264286979203325016241548776760013264529550442741038680280123140495491625026141094302524439617427794260227 (-2230503294049793219499/500000000000000000000:ℚ) true)
private def leaf_adv350Common_109_3 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 2328510310156714873102397149837429954766280261371567795408112985417309284692706960194993003032727659275431982370650343908699584919471522783527794082375519567128540130078957287589490763761526717216054403740197898486181432288336506186434275574395013 (-142560220506790168347/31250000000000000000:ℚ) true)
private def leaf_adv350Common_109_4 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 2140783121181641626759337679336720630702250670677974011493815364125472963777622606877699374582987514150409084422741552395912352552045570896328022818450177984154242636755598549829136840080176321737524161175622360254190821607423264951399426338730113 (-56567683981930140951/12500000000000000000:ℚ) true)
private def leaf_adv350Common_109_5 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 2795993185114527332200870588337444327808521621412333360486973214527823543647367594657913091762757635886808310872623035653728182694300699658754407487246258543222244063962729795846470986453994959991952989559142720591339509789382561992819776135807105 (-35190282516279614619/7812500000000000000:ℚ) true)
private def leaf_adv350Common_109_6 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 1776872560889899031875758946483161189822653147116866552932697235910647077759183105651948267440235751555875374542672461806464893596918949840118058787234738618307319422184809907988212923347644902175091797275460348644112173289686394429907768803406342 (-1158989877489220319001/250000000000000000000:ℚ) true)
private def leaf_adv350Common_109_7 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 1458246101521589581318085769613174061029039818009100323532067449272577293475157269674398687110474722618449178663330426718474340235744898348800900018734543278470174975239853941147481650821099606020365496979517676953909005061947097651132744170443270 (-230366984972832781851/50000000000000000000:ℚ) true)
private def leaf_adv350Common_109_8 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 2581109413390432206984283210104614559478777428466213865866024952437839290118752417194713167129228530496952093274567230226318276464191654543736636992586265267084171936739372929649155054828494883538532901634782302775394726015364298115441293692305538 (-231829901624795866059/50000000000000000000:ℚ) true)
private def leaf_adv350Common_109_9 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 2197607966225574965567530246318709159402333536893927340229652848394584092276417251417572347277773688979398147959384146903308607322074270079822589834125335123227265668351448571490916993367843037317736605570193999097046990499220434105722295422218370 (-57806338650714286479/12500000000000000000:ℚ) true)
private def leaf_adv350Common_109_10 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 1343374445695034174921412979482705589608614754419628630958726167381685763727061880652589927781532007562217405245339073284857162496040839927302125934687644848195630451954354126374325610861315838598479767611190838329122359055162765908714470650073606 (-2318265572143225432989/500000000000000000000:ℚ) true)
private def leaf_adv350Common_109_11 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 1121256633672275546243540358091490119148921798695951899101165382088905350217922202461540022927629679981132593111842103897573242063862105299978076807602736391140774695471204263120837880805307674894231762579928662348623836239029256070076557516759169 (-35834408804082549447/7812500000000000000:ℚ) true)
private def leaf_adv350Common_109_12 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 1393482412262822630316579647412750921202293927331209080308933528725102933654512577106132780581881256336097425810272191963577477748397271156450628420019321596285148467497931507608072668135287607466282085796578901951430161771566884450378209444700422 (-230746577016812058951/50000000000000000000:ℚ) true)
private def leaf_adv350Common_109_13 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 1109011580527301722566288135117173075275074064885885460852830102531617415704612946219209541151070225100600066881114347877901380241159519095675907948008445123752376236072196410344784313307627158457501321617928070377996156935272263413529608214782213 (-1153072829870235039207/250000000000000000000:ℚ) true)
private def leaf_adv350Common_109_14 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 752624337754113641214413666175410160189755831917035955663952554092088953360413851942732182726492677204471290797358348871986502402731589164581941069450016361869621501728100920316844299028749015906626294260025475952318872079194527836310613996724353 (-2285222319404871813969/500000000000000000000:ℚ) true)
private def leaf_adv350Common_109_15 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 1882502869651110383489172695749227219407351142430927654517567592280551997432088348807726593331884324866638991512419153118559346942571254173259517815226024257284625557896018348980908206967920209742712537893261814300916367196946366693841815710519426 (-579078704323338846909/125000000000000000000:ℚ) true)
private def leaf_adv350Common_109_16 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 1873771234985910768615517195035001526392717142942824394757426251051383941530076642692570411487119131367953522452167266036706023064967857180571002375952681011301933194867052616885865480001975336226992137172251752970160867741194625720369881883152513 (-2319225229348735119/500000000000000000:ℚ) true)
private def leaf_adv350Common_109_17 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 946225500458994015702257140554873523099443983519855861647364589877689957374328210171637168539797140667453448153145578944592357655191163872228912455087755077256608401055822179628079795483986859186576360327395828106545718036237036207048508486979846 (-71987359927499178993/15625000000000000000:ℚ) true)
private def leaf_adv350Common_109_18 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 1370865444996023233219701715664827643804622132318626954483409999256210143630432315636296377054317542919803731144386165992472831405546655717963196865315511351369508972522195925956662744280620445390132321734414280642323175337287859944913453122982018 (-142489579250755551/31250000000000000:ℚ) true)
private def leaf_adv350Common_109_19 : ReplayLeaf 80 11 := (decodeReplayLeaf 16 1455935035441174654894543912261560123035076250481700663646793349385041512889672804116033703769371750504406780817557066316963740620242855403598536545701213422712021438853195304836929883036877743943764586531779935968793089922904423151510974041268485 (-1155900954975114681213/250000000000000000000:ℚ) true)

private def tree_adv350Common_109 : ChartTree 80 11 :=
  .split 1 false
    (.split 2 true
      (.split 0 false
        (.leaf leaf_adv350Common_109_0)
        (.split 1 true
          (.leaf leaf_adv350Common_109_1)
          (.leaf leaf_adv350Common_109_2)))
      (.split 2 false
        (.leaf leaf_adv350Common_109_3)
        (.split 1 true
          (.leaf leaf_adv350Common_109_4)
          (.leaf leaf_adv350Common_109_5))))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350Common_109_6)
          (.leaf leaf_adv350Common_109_7))
        (.split 2 true
          (.leaf leaf_adv350Common_109_8)
          (.leaf leaf_adv350Common_109_9)))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350Common_109_10)
          (.split 0 false
            (.leaf leaf_adv350Common_109_11)
            (.split 0 true
              (.leaf leaf_adv350Common_109_12)
              (.split 2 false
                (.leaf leaf_adv350Common_109_13)
                (.leaf leaf_adv350Common_109_14)))))
        (.split 2 true
          (.leaf leaf_adv350Common_109_15)
          (.split 0 false
            (.leaf leaf_adv350Common_109_16)
            (.split 0 true
              (.split 1 true
                (.leaf leaf_adv350Common_109_17)
                (.leaf leaf_adv350Common_109_18))
              (.leaf leaf_adv350Common_109_19))))))

private theorem support_adv350Common_109 : ∀ j, ((model_adv350Common_109.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_109_0_valid : leaf_adv350Common_109_0.Valid model_adv350Common_109 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_adv350Common_109_0 (by decide +kernel)
private theorem leaf_adv350Common_109_1_valid : leaf_adv350Common_109_1.Valid model_adv350Common_109 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_109_1 (by decide +kernel)
private theorem leaf_adv350Common_109_2_valid : leaf_adv350Common_109_2.Valid model_adv350Common_109 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_109_2 (by decide +kernel)
private theorem leaf_adv350Common_109_3_valid : leaf_adv350Common_109_3.Valid model_adv350Common_109 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_adv350Common_109_3 (by decide +kernel)
private theorem leaf_adv350Common_109_4_valid : leaf_adv350Common_109_4.Valid model_adv350Common_109 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true false) leaf_adv350Common_109_4 (by decide +kernel)
private theorem leaf_adv350Common_109_5_valid : leaf_adv350Common_109_5.Valid model_adv350Common_109 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true true) leaf_adv350Common_109_5 (by decide +kernel)
private theorem leaf_adv350Common_109_6_valid : leaf_adv350Common_109_6.Valid model_adv350Common_109 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350Common_109_6 (by decide +kernel)
private theorem leaf_adv350Common_109_7_valid : leaf_adv350Common_109_7.Valid model_adv350Common_109 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350Common_109_7 (by decide +kernel)
private theorem leaf_adv350Common_109_8_valid : leaf_adv350Common_109_8.Valid model_adv350Common_109 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350Common_109_8 (by decide +kernel)
private theorem leaf_adv350Common_109_9_valid : leaf_adv350Common_109_9.Valid model_adv350Common_109 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350Common_109_9 (by decide +kernel)
private theorem leaf_adv350Common_109_10_valid : leaf_adv350Common_109_10.Valid model_adv350Common_109 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_adv350Common_109_10 (by decide +kernel)
private theorem leaf_adv350Common_109_11_valid : leaf_adv350Common_109_11.Valid model_adv350Common_109 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false) leaf_adv350Common_109_11 (by decide +kernel)
private theorem leaf_adv350Common_109_12_valid : leaf_adv350Common_109_12.Valid model_adv350Common_109 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350Common_109_12 (by decide +kernel)
private theorem leaf_adv350Common_109_13_valid : leaf_adv350Common_109_13.Valid model_adv350Common_109 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350Common_109_13 (by decide +kernel)
private theorem leaf_adv350Common_109_14_valid : leaf_adv350Common_109_14.Valid model_adv350Common_109 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350Common_109_14 (by decide +kernel)
private theorem leaf_adv350Common_109_15_valid : leaf_adv350Common_109_15.Valid model_adv350Common_109 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv350Common_109_15 (by decide +kernel)
private theorem leaf_adv350Common_109_16_valid : leaf_adv350Common_109_16.Valid model_adv350Common_109 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_adv350Common_109_16 (by decide +kernel)
private theorem leaf_adv350Common_109_17_valid : leaf_adv350Common_109_17.Valid model_adv350Common_109 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_adv350Common_109_17 (by decide +kernel)
private theorem leaf_adv350Common_109_18_valid : leaf_adv350Common_109_18.Valid model_adv350Common_109 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv350Common_109_18 (by decide +kernel)
private theorem leaf_adv350Common_109_19_valid : leaf_adv350Common_109_19.Valid model_adv350Common_109 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_109) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_adv350Common_109_19 (by decide +kernel)

private theorem valid_adv350Common_109 : tree_adv350Common_109.Valid model_adv350Common_109 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_109_0_valid,⟨leaf_adv350Common_109_1_valid,leaf_adv350Common_109_2_valid⟩⟩,⟨leaf_adv350Common_109_3_valid,⟨leaf_adv350Common_109_4_valid,leaf_adv350Common_109_5_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_109_6_valid,leaf_adv350Common_109_7_valid⟩,⟨leaf_adv350Common_109_8_valid,leaf_adv350Common_109_9_valid⟩⟩,⟨⟨leaf_adv350Common_109_10_valid,⟨leaf_adv350Common_109_11_valid,⟨leaf_adv350Common_109_12_valid,⟨leaf_adv350Common_109_13_valid,leaf_adv350Common_109_14_valid⟩⟩⟩⟩,⟨leaf_adv350Common_109_15_valid,⟨leaf_adv350Common_109_16_valid,⟨⟨leaf_adv350Common_109_17_valid,leaf_adv350Common_109_18_valid⟩,leaf_adv350Common_109_19_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_109 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_109.orders model_adv350Common_109.signs := by
    simpa only [model_adv350Common_109,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_109.orders model_adv350Common_109.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_109.orders model_adv350Common_109.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_109.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_109_0_valid
    · exact cap_adv350Common_109_1_valid
    · exact cap_adv350Common_109_2_valid
    · exact cap_adv350Common_109_3_valid
    · exact cap_adv350Common_109_4_valid
    · exact cap_adv350Common_109_5_valid
    · exact cap_adv350Common_109_6_valid
    · exact cap_adv350Common_109_7_valid
    · exact cap_adv350Common_109_8_valid
    · exact cap_adv350Common_109_9_valid
    · exact cap_adv350Common_109_10_valid
  have hExtra : model_adv350Common_109.extra.eval (chartPoint p X)≤model_adv350Common_109.extra.bound := by
    simp only [model_adv350Common_109,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_109.signs i (model_adv350Common_109.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_109 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_109,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_109 valid_adv350Common_109
private def cap_adv350Common_110_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_110_3_valid : cap_adv350Common_110_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_110_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_110_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_110_4_valid : cap_adv350Common_110_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_110_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_110 : ChartReplay 64 14 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 102662823374607620313173173462832362595630709490964592975255243377025937574277236556728400684207561613953747596119834360174881145683702810071012705131940668905706458964699979624555936796598682597878010967429914909073419041465211274458252902465874059557638028536191947925642860942611692076629158305873142009627852544775299743438913130094355193595988197006944676908 j.val
  caps := ![cap_adv350Common_109_1,cap_adv350Common_109_2,cap_adv350Common_109_6,cap_adv350Common_110_3,cap_adv350Common_110_4]
  extra := asRow 0 0

private def leaf_adv350Common_110_0 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 2177595327439580575188515115212851615541300016059977232093756813766688585242801242014395628743097442378558930484192152533917669867259472825409206499299317348020777391325970522023801031605780823306338222942515372054601464386893595027345710299755008 (-1158720927685918281141/250000000000000000000:ℚ) true)
private def leaf_adv350Common_110_1 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 2149855736225516479749977424032683482451463366670209726206259052998814579678886064482722017499317513840878916202599712810048817254929284221241235144611094702207679015751273279172768517455110900820496919389251943567935902121668310859758850250719365 (-1105625142770850577317/250000000000000000000:ℚ) true)
private def leaf_adv350Common_110_2 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 1628125620552981017983169638952310877120060008749897868621553231492396474289799028058692572584631169041702369850455415230936598427967961502221976856158584548090158167743724135715376337953557762874440855293678451694725981522406076912448684311683206 (-7135877073522322611/1562500000000000000:ℚ) true)
private def leaf_adv350Common_110_3 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 3797925569557180361755801648444405844426288062359496733612324445014488842319850113887658922045663517139057540130046300640453939548259862080456228883283999000286867414180891602884469474197018396426433997557091540775275524739440780266260829838786690 (-69787366751276915661/15625000000000000000:ℚ) true)
private def leaf_adv350Common_110_4 : ReplayLeaf 14 5 := (decodeReplayLeaf 16 3727509852470880983963123903524943263845037901094214710983994547248055969758503032862938132124484057858294225215197250434185991798922278982152241355085904674599048805760319445921939723005094127567082664162472804989102793437837497058902975848722562 (-2146611764729142141/500000000000000000:ℚ) true)

private def tree_adv350Common_110 : ChartTree 14 5 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.leaf leaf_adv350Common_110_0)
        (.split 1 false
          (.leaf leaf_adv350Common_110_1)
          (.leaf leaf_adv350Common_110_2)))
      (.leaf leaf_adv350Common_110_3))
    (.leaf leaf_adv350Common_110_4)

private theorem support_adv350Common_110 : ∀ j, ((model_adv350Common_110.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_110_0_valid : leaf_adv350Common_110_0.Valid model_adv350Common_110 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_110) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv350Common_110_0 (by decide +kernel)
private theorem leaf_adv350Common_110_1_valid : leaf_adv350Common_110_1.Valid model_adv350Common_110 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_110) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_adv350Common_110_1 (by decide +kernel)
private theorem leaf_adv350Common_110_2_valid : leaf_adv350Common_110_2.Valid model_adv350Common_110 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_110) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_adv350Common_110_2 (by decide +kernel)
private theorem leaf_adv350Common_110_3_valid : leaf_adv350Common_110_3.Valid model_adv350Common_110 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_110) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350Common_110_3 (by decide +kernel)
private theorem leaf_adv350Common_110_4_valid : leaf_adv350Common_110_4.Valid model_adv350Common_110 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_110) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350Common_110_4 (by decide +kernel)

private theorem valid_adv350Common_110 : tree_adv350Common_110.Valid model_adv350Common_110 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_110_0_valid,⟨leaf_adv350Common_110_1_valid,leaf_adv350Common_110_2_valid⟩⟩,leaf_adv350Common_110_3_valid⟩,leaf_adv350Common_110_4_valid⟩

theorem middlePrimal_replay_adv350Common_110 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_110.orders model_adv350Common_110.signs := by
    simpa only [model_adv350Common_110,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_110.orders model_adv350Common_110.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_110.orders model_adv350Common_110.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_110.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_109_1_valid
    · exact cap_adv350Common_109_2_valid
    · exact cap_adv350Common_109_6_valid
    · exact cap_adv350Common_110_3_valid
    · exact cap_adv350Common_110_4_valid
  have hExtra : model_adv350Common_110.extra.eval (chartPoint p X)≤model_adv350Common_110.extra.bound := by
    simp only [model_adv350Common_110,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_110.signs i (model_adv350Common_110.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_110 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_110,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_110 valid_adv350Common_110

private def model_adv350Common_111 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_111_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 141282202110239488699793741743126595982180648127793302415745774497055609998331284211016727686957705563036920498824194751028635769798352172997225034109956506318697195310324142246125682820632527916943862272159811104769 (-2046540078768567968781/500000000000000000000:ℚ) true)

private def tree_adv350Common_111 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_111_0

private theorem support_adv350Common_111 : ∀ j, ((model_adv350Common_111.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_111_0_valid : leaf_adv350Common_111_0.Valid model_adv350Common_111 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_111) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_111_0 (by decide +kernel)

private theorem valid_adv350Common_111 : tree_adv350Common_111.Valid model_adv350Common_111 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_111_0_valid

theorem middlePrimal_replay_adv350Common_111 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_111.orders model_adv350Common_111.signs := by
    simpa only [model_adv350Common_111,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_111.orders model_adv350Common_111.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_111.orders model_adv350Common_111.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_111.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_111.extra.eval (chartPoint p X)≤model_adv350Common_111.extra.bound := by
    simp only [model_adv350Common_111,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_111.signs i (model_adv350Common_111.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_111 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_111,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_111 valid_adv350Common_111

private def model_adv350Common_112 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_112_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 141282202110239488699793741743126595982180648127793302415745774497055609998331284211016727686957705563036920498824194751028635769798352172997225034109956506318697195310324142246125682820632527916943862272159811104769 (-2046540057436466294781/500000000000000000000:ℚ) true)

private def tree_adv350Common_112 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_112_0

private theorem support_adv350Common_112 : ∀ j, ((model_adv350Common_112.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_112_0_valid : leaf_adv350Common_112_0.Valid model_adv350Common_112 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_112) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_112_0 (by decide +kernel)

private theorem valid_adv350Common_112 : tree_adv350Common_112.Valid model_adv350Common_112 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_112_0_valid

theorem middlePrimal_replay_adv350Common_112 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_112.orders model_adv350Common_112.signs := by
    simpa only [model_adv350Common_112,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_112.orders model_adv350Common_112.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_112.orders model_adv350Common_112.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_112.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_112.extra.eval (chartPoint p X)≤model_adv350Common_112.extra.bound := by
    simp only [model_adv350Common_112,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_112.signs i (model_adv350Common_112.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_112 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_112,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_112 valid_adv350Common_112
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_109 p ha hb X h
  · exact middlePrimal_replay_adv350Common_110 p ha hb X h
  · exact middlePrimal_replay_adv350Common_111 p ha hb X h
  · exact middlePrimal_replay_adv350Common_112 p ha hb X h

#print axioms solution
