-- Prove2me | solution 1 for Hlawka350.advB4Span17p6
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:25:37.988526+00:00
-- url     : https://prove2.me/submissions/fc384222-85db-40d3-bd31-3d31557ab782

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB4Span17N64 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLowerB4Span17N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB4Span17N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB4Span17N64 : supportGridAdverse375BLowerB4Span17N64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (37/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2060337413637/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (279353823597/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12060337413637/10000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12060337413637/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(37/10:ℚ)) ⟨12060337413637, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6728553265811/5000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6728553265811/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(37/10:ℚ)) ⟨6728553265811, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (37/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(134953/100000:ℚ),(1978521/1000000:ℚ),(743101/1000000:ℚ),(2060337413637/10000000000000:ℚ),(279353823597/2000000000000:ℚ)⟩
private def cap_adv350B4Span17_7_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(127741/20000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_7_0_valid : cap_adv350B4Span17_7_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_7_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_7_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_7_1_valid : cap_adv350B4Span17_7_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_7_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_7_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9829564111137/10000000000000:ℚ),(7456141/100000000:ℚ),(635967/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_7_2_valid : cap_adv350B4Span17_7_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_7_2) (p:=(37/10:ℚ)) (caps:=![⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_7_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_7_3_valid : cap_adv350B4Span17_7_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_7_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_7_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(4030653/100000000:ℚ),(7456141/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_7_4_valid : cap_adv350B4Span17_7_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_7_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_7_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_7_5_valid : cap_adv350B4Span17_7_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_7_5) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_7_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_7_6_valid : cap_adv350B4Span17_7_6.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_7_6) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_7_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_7_7_valid : cap_adv350B4Span17_7_7.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_7_7) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_7_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_7_8_valid : cap_adv350B4Span17_7_8.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_7_8) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_7_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_7_9_valid : cap_adv350B4Span17_7_9.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_7_9) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_7_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_7_10_valid : cap_adv350B4Span17_7_10.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_7_10) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_7 : ChartReplay 64 133 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 85999058531151714402982486169662116157345856698619730672390132931040342123807586085202096425754698500611615507748812501517074899352597924606253076747055395953134189801375660723054804749497655093553070359516644790562307256812480586199212324178089986883722452141565439496235704659702379891987589528389820073542741759439254643974219866527607492477766906455994993509510675754309379897574434198255111325563474675233288870343031723960798529666634967657582439802685344969792232189599569251259690727007071755705540622379295082435104617980995378832846274131058896845142227638789179910126598043810852761564120314854947204423208163717825247348557483506925281727277685922488863154565045540459493914547433822722449400943047419920500681000638015670080329571333837316241533932560715269985039389974901921004537439026086041986967628302995851859340388870655112489340201159792730952697374249246978371194532224120659721854831311834855783508124660449595729221373851864552874160275219875633761233545087797649048430653634140266186721516881660108019658596458652081833270069318929810560771352137072566813501737093106776381575132955781312450855238655384274080623291891086503617456123279048102940857499366389605648826337925751568297624484187616290579637920798141227954935167531721837460411561261985061923744039539580202315055102268282915836134255100045003885939661929433119582110133466816210012248338832977514870868935543481209662560372885166805788642283297359045730763123660629435570927347327505312892884135321068699684742740885400566173457105944323318780840203106687995898520775483559189010022330286926828488598347474753484824218548978480317610574370954711067523113277634240456913923002666930968315962999799775269135819945535123405692851108127889186375321508707417689758996428927358344137344194215977631365996601229031142311036204875506663187307827637499447690011824428115133448209726843767949237849312367582184492994848541794580569808291574405361009695689121751851617389515911755612050295264162909163952204878454067021803253478944370463621012052333298932148738325174881455723750033310312100765001827389245616338849499444054091690919223017713632713185089413564215942217724991767772621116411854688059974310776339229432691983998850540689606313903615951006974998266671557208354499627423425398346542490515104796310904124160889798792953366315100815911790376446606005049724649862758699205229426686633874649512994875720960802479725265620354129653787539650888816262322412319926233504452114461448311749353717375563590966748333900620204164696149808206130965847101850682803081209589256915923292729067009894018665792407887130619457882911924015379286678927677886135871415773948089980393835925953428129115410302332319176082077698325723582071777278877441091831502422719329008144290121278588294776846476044928166341617937055943360632301958650517080211161635298287180385800422674357735572147331270484161816945484736878191058549541140112205618741181907491525364961034004594550345976917754126755991201653185747949120774039163636358490136730066203316948207011701927436867568954772167558839680036254753700362579083759793597308801204523846976381068735703804571643175400363799400625341353587179287501352853598796611432067017043844675456349186531663765027194364309514932389309618358720489178376574861399066433182161083904591423267972734603572641692741294977370182796416862705054827308454302636749620123367854192793379509968526905434954225949231062838149268910086500691791385174588131666162734 j.val
  caps := ![cap_adv350B4Span17_7_0,cap_adv350B4Span17_7_1,cap_adv350B4Span17_7_2,cap_adv350B4Span17_7_3,cap_adv350B4Span17_7_4,cap_adv350B4Span17_7_5,cap_adv350B4Span17_7_6,cap_adv350B4Span17_7_7,cap_adv350B4Span17_7_8,cap_adv350B4Span17_7_9,cap_adv350B4Span17_7_10]
  extra := asRow 0 0

private def leaf_adv350B4Span17_7_0 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4420969105818921323157399027919429107804487181224653363096866300210080900153166821028261967964342197869064688238422137698235753825518335348023666632997710758071707234244803761596614179599659845963093211574513805802648232279532934679961263636308098 (-509192710093624851/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_1 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4407834107169540051281724700723357796607692874588995296949013143192231860807392322541938583791515652856829233690055333470866887013017428702775596001341920168688090276337781704679339192310932229256421670001871279099206803594144659914018007723843712 (-2538399330678024291/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_2 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4422838832694060065067451845467509389765419070995991580798942303696916151467514070579023341697122515884857703793683628941448739533972559052422391309606606447855639161419843134375799873214612832184772458224785932113452002215107412772054448624996482 (-2547040281843191883/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_3 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4288005824489394121309364910343333157858051331095416356049688406025780275574774227777587553286557893667643631079406548331967209561830393400462840543497137262938740953263762243599868637286146912776646000267227806455391211069855269737530335167287426 (-308674024946993073/62500000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_4 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4353252449902849201464962338092916360852310338884644393906074353766163568867291763457996824897599237279225536494503985044614701365650742005064593612774867436159122642363101193596145003327248046473497981776500839524812829229839424706170462808432770 (-125348332140150669/25000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_5 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4279503715383501659806792291540348203086666987330299784101273412598747642334256256670387471663362260873712900838400906360011967162479372483233418670073623275153113355004068326681974226803151112387064395248228721009379424464823574653773333136875650 (-2464495964110042761/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_6 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4260292019737393857643379912702069712681794453207404934393546462330117630890631703256456677383864489489956856925671118360070955410163214310003418956956182368737314636474806626348538067225021876789406517107752984860386457986207894591312375848644738 (-2453432249649181203/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_7 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4398069451205872309021557104916717010039205728075990312559177434956922628463151771242384733101669739317097859460014789211527766964957348326108986358672698397073075830058175515630457729267760187715436359818071160083734624184396435441042784681042050 (-1273226793282459006213/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_8 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4423484640310656778661341670488600503944826661340474149708061905075363789627898080812628724698899617834164555883000245841248139571927542926778816538048933168636031806995769404646652279767295459751609929640116761876080890178878447367086009476190338 (-2547412226652476367/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_9 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4070391005963339599687072697598418902447195621719855014557577743633086876528633287641779988289486732458218308686023292915414080886992613838194312639196204186830431095889350746269739347705332532947424212198754895478945605537400221292984132243194117 (-632607368448971121/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_10 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3422357418610772934989187803881373568711404794513528644067762888174064456176475815167879244729936314788369441358046603638007929281339357672106453585768240424825804108025691888544998819274895282892412206173150785412990282470586610333700214890745986 (-2487912584783359683/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_11 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3901648357345822563645493105934421366180307665417912402767082999001010729190076983280061173212092028513089584301076283698080311670123838593628089073690576092461882011837684721130394333141065407284049370464744569135464627304297285550818735994413186 (-250073069734392477/50000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_12 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 2754479768212093981511979885367512098878897860661989852297732481692895073466537526517181328528513423156434432524372061332041429241769440110702779436585179855788865028786925506483459571010968360030575383479316397300961350991833827645844064615755906 (-502816973101323840621/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_13 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4290691679865412985816049233486514658931894394982171246501701631678557771428184404161332723992856106453738852089751769935203702247875899146038791319640823511930752126148632925296498739057818407097278151983356227427759259563623071338217564564979842 (-247093893754239273/50000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_14 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3206388896382492943579720803807606727162806701819538883385536952146470174263704470993597353904998752984638065544169273458284592995868590538718482377410237627839260115929305572539190316151531038674538490686400505646938699472387809127320828491571330 (-2483670709956419896827/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_15 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4019471000262898322056566852422230167612333089926650458039324735677812707760074121499135477917509701876281578815454689971272714903529716398962831914443263324594667456692011575599402556617416250768483246295316707016771389191399645433559512867307783 (-2504179318342461567549/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_16 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 2886885593116259063496986059358205328682660379983003954356073594558827670521903676340617926336996396412594406047532592273200318990126033091199711680942805990235505473945159671891712817076646458956729189200372465036818597124454242063308402649628929 (-50960352647758821/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_17 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 1847682133625572320046991733452721729536026949429567413981804950226833866908020639862831533062038068426895888285149291470180271821330034656627286146710914564663777086340639748807337666777081571178494378379771423974394423238616624416986930706809093 (-127409666885548873089/25000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_18 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 4423340236123094983794033773209973052639936023845906726640633455546646607483538680130420267014896453223299448220144897799245650882800519324943553819709515053875555941832836578185008018485463936812365123996868882577625314631189646477374532517134466 (-39802016091311757/7812500000000000:ℚ) true)
private def leaf_adv350B4Span17_7_19 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3784662029301447160046998112089138832311197496630778534024990130878437984526051910453299313888906849147594430440768075038525222771899709963709392399737301445577748596311277922789260022078300389112645550790106553007503769048003825871115705821044866 (-1267651963963722399/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_20 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3137983247037598097299386395020176221952487293402580728761908971369037004430208096654888125684278298479310777526804136702385427651102065766945133204551103773100272538498057780790389173479130173483794622731394163103391917898982728878327759827034242 (-2450686553276256536541/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_7_21 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 2171359431598269622056866002122554110552588637556343788898839798907162314371889888365295800053420099499343451032818664965845834432809982214335571166665588293635694774671407180277551619373635135925427120074737690396412845235507755205544941507473538 (-621586861700899063227/125000000000000000000:ℚ) true)

private def tree_adv350B4Span17_7 : ChartTree 133 11 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.leaf leaf_adv350B4Span17_7_0)
                      (.leaf leaf_adv350B4Span17_7_1))
                    (.leaf leaf_adv350B4Span17_7_2))
                  (.leaf leaf_adv350B4Span17_7_3))
                (.leaf leaf_adv350B4Span17_7_4))
              (.leaf leaf_adv350B4Span17_7_5))
            (.leaf leaf_adv350B4Span17_7_6))
          (.leaf leaf_adv350B4Span17_7_7))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350B4Span17_7_8)
            (.split 2 false
              (.leaf leaf_adv350B4Span17_7_9)
              (.leaf leaf_adv350B4Span17_7_10)))
          (.split 0 false
            (.leaf leaf_adv350B4Span17_7_11)
            (.leaf leaf_adv350B4Span17_7_12))))
      (.split 1 false
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350B4Span17_7_13)
            (.leaf leaf_adv350B4Span17_7_14))
          (.leaf leaf_adv350B4Span17_7_15))
        (.split 0 false
          (.leaf leaf_adv350B4Span17_7_16)
          (.leaf leaf_adv350B4Span17_7_17))))
    (.split 1 false
      (.leaf leaf_adv350B4Span17_7_18)
      (.split 1 true
        (.leaf leaf_adv350B4Span17_7_19)
        (.split 0 false
          (.leaf leaf_adv350B4Span17_7_20)
          (.leaf leaf_adv350B4Span17_7_21))))

private def supportIndex_adv350B4Span17_7 {n : ℕ} (start : ℕ) (h : start+n≤133)
    (j : Fin n) : Fin 133 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv350B4Span17_7_through64 : ∀ j : Fin 64, ((model_adv350B4Span17_7.support (supportIndex_adv350B4Span17_7 0 (by decide) j)).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem support_adv350B4Span17_7_through128 : ∀ j : Fin 64, ((model_adv350B4Span17_7.support (supportIndex_adv350B4Span17_7 64 (by decide) j)).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem support_adv350B4Span17_7_through133 : ∀ j : Fin 5, ((model_adv350B4Span17_7.support (supportIndex_adv350B4Span17_7 128 (by decide) j)).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem support_adv350B4Span17_7 : ∀ j, ((model_adv350B4Span17_7.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv350B4Span17_7 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv350B4Span17_7_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv350B4Span17_7 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv350B4Span17_7_through128 a
    rwa [hEq] at hValid
  by_cases ht133 : j.val<133
  · let a : Fin 5 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv350B4Span17_7 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv350B4Span17_7_through133 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv350B4Span17_7_0_valid : leaf_adv350B4Span17_7_0.Valid model_adv350B4Span17_7 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350B4Span17_7_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_1_valid : leaf_adv350B4Span17_7_1.Valid model_adv350B4Span17_7 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B4Span17_7_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_2_valid : leaf_adv350B4Span17_7_2.Valid model_adv350B4Span17_7 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B4Span17_7_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_3_valid : leaf_adv350B4Span17_7_3.Valid model_adv350B4Span17_7 (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B4Span17_7_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_4_valid : leaf_adv350B4Span17_7_4.Valid model_adv350B4Span17_7 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_7_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_5_valid : leaf_adv350B4Span17_7_5.Valid model_adv350B4Span17_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B4Span17_7_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_6_valid : leaf_adv350B4Span17_7_6.Valid model_adv350B4Span17_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv350B4Span17_7_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_7_valid : leaf_adv350B4Span17_7_7.Valid model_adv350B4Span17_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B4Span17_7_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_8_valid : leaf_adv350B4Span17_7_8.Valid model_adv350B4Span17_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv350B4Span17_7_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_9_valid : leaf_adv350B4Span17_7_9.Valid model_adv350B4Span17_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false) leaf_adv350B4Span17_7_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_10_valid : leaf_adv350B4Span17_7_10.Valid model_adv350B4Span17_7 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true) leaf_adv350B4Span17_7_10 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_11_valid : leaf_adv350B4Span17_7_11.Valid model_adv350B4Span17_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_adv350B4Span17_7_11 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_12_valid : leaf_adv350B4Span17_7_12.Valid model_adv350B4Span17_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_adv350B4Span17_7_12 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_13_valid : leaf_adv350B4Span17_7_13.Valid model_adv350B4Span17_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_adv350B4Span17_7_13 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_14_valid : leaf_adv350B4Span17_7_14.Valid model_adv350B4Span17_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_adv350B4Span17_7_14 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_15_valid : leaf_adv350B4Span17_7_15.Valid model_adv350B4Span17_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 2 true true) leaf_adv350B4Span17_7_15 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_16_valid : leaf_adv350B4Span17_7_16.Valid model_adv350B4Span17_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv350B4Span17_7_16 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_17_valid : leaf_adv350B4Span17_7_17.Valid model_adv350B4Span17_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_adv350B4Span17_7_17 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_18_valid : leaf_adv350B4Span17_7_18.Valid model_adv350B4Span17_7 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) leaf_adv350B4Span17_7_18 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_19_valid : leaf_adv350B4Span17_7_19.Valid model_adv350B4Span17_7 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false) leaf_adv350B4Span17_7_19 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_20_valid : leaf_adv350B4Span17_7_20.Valid model_adv350B4Span17_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv350B4Span17_7_20 (by decide +kernel)
private theorem leaf_adv350B4Span17_7_21_valid : leaf_adv350B4Span17_7_21.Valid model_adv350B4Span17_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_adv350B4Span17_7_21 (by decide +kernel)

private theorem valid_adv350B4Span17_7 : tree_adv350B4Span17_7.Valid model_adv350B4Span17_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_7_0_valid,leaf_adv350B4Span17_7_1_valid⟩,leaf_adv350B4Span17_7_2_valid⟩,leaf_adv350B4Span17_7_3_valid⟩,leaf_adv350B4Span17_7_4_valid⟩,leaf_adv350B4Span17_7_5_valid⟩,leaf_adv350B4Span17_7_6_valid⟩,leaf_adv350B4Span17_7_7_valid⟩,⟨⟨leaf_adv350B4Span17_7_8_valid,⟨leaf_adv350B4Span17_7_9_valid,leaf_adv350B4Span17_7_10_valid⟩⟩,⟨leaf_adv350B4Span17_7_11_valid,leaf_adv350B4Span17_7_12_valid⟩⟩⟩,⟨⟨⟨leaf_adv350B4Span17_7_13_valid,leaf_adv350B4Span17_7_14_valid⟩,leaf_adv350B4Span17_7_15_valid⟩,⟨leaf_adv350B4Span17_7_16_valid,leaf_adv350B4Span17_7_17_valid⟩⟩⟩,⟨leaf_adv350B4Span17_7_18_valid,⟨leaf_adv350B4Span17_7_19_valid,⟨leaf_adv350B4Span17_7_20_valid,leaf_adv350B4Span17_7_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_7 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_7.orders model_adv350B4Span17_7.signs := by
    simpa only [model_adv350B4Span17_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_7.orders model_adv350B4Span17_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_7.orders model_adv350B4Span17_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_7.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_7_0_valid
    · exact cap_adv350B4Span17_7_1_valid
    · exact cap_adv350B4Span17_7_2_valid
    · exact cap_adv350B4Span17_7_3_valid
    · exact cap_adv350B4Span17_7_4_valid
    · exact cap_adv350B4Span17_7_5_valid
    · exact cap_adv350B4Span17_7_6_valid
    · exact cap_adv350B4Span17_7_7_valid
    · exact cap_adv350B4Span17_7_8_valid
    · exact cap_adv350B4Span17_7_9_valid
    · exact cap_adv350B4Span17_7_10_valid
  have hExtra : model_adv350B4Span17_7.extra.eval (chartPoint p X)≤model_adv350B4Span17_7.extra.bound := by
    simp only [model_adv350B4Span17_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_7.signs i (model_adv350B4Span17_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_7 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_7 valid_adv350B4Span17_7
private def cap_adv350B4Span17_8_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_8_8_valid : cap_adv350B4Span17_8_8.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_8_8) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_8_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_8_11_valid : cap_adv350B4Span17_8_11.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_8_11) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_8 : ChartReplay 64 89 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 636053411811896642117955443979028305836964308902145083190469263211352759953491334640940561701376226860831461446796024194253141028846908742682908782523960144086654747870220623211253574973649780889510119201620794374106100176131809473679125830487378662784724029833213339032254546646038177067389168989195113293511678325021692481785119268406093641308033103480797671729243597308668275199942849545081918901381127470525428804792431119557986616612952004801436294569492849595728307413389387653536272505240629113299036295827410750124912413281045867758974696672613803532739999439531952699390211898006647817774642206522426103850962626873369650264275382019007235890498797236017898311868833228869979707852775476813715668350191602762352184206873181661594977790889973196052071876219447366359787038123353195484989899279817846761669435506813241128183345205562762925895814261729481416449345797521568146953877784454638972428336558247547358735526958264653675091873792509423336454738771711423282480077176353582567395848880293911187329714494579441609384460138847329068368041252630519799658263158932979018502083407526852916552647058087131322112150176901586840237514487921180514899300790804345135908462522950692084093782165787987390934619768400323949360694033005222630226379428269198160599047283095165622226534739148440303094795578663719566604508624646114146880351922443930829752894877305532170780399130725685312783929607669787280731277468679840028542825964160175533813634427625203860283398006734567006401832398149309409000296154454356786015224221208662307642241370195152905925330701036982719686051237485992236506199327550006823098774318481749250888999854080100453731275859475397382596440194136349030403089845582356462510546542165108331870237872024809503353767941306715483961099233919034361205129238837473687450961570397298789719355764105073759998891047297660261600676433789634126728449741988953901556701444402709318543196856421290979593957592995399204206415759650981174131470356422143018343615617219373765996995926067687559045284111381980628234906456095143465180494460908220509232344217073084391449657740891735181826092494796819288734460141044417119014269822972098965504837848644688463268753541352948147854231870316725055848511336739461170567959565115101789795059328308785379844481806769825288514254054840975484401663310255972274 j.val
  caps := ![cap_adv350B4Span17_7_0,cap_adv350B4Span17_7_3,cap_adv350B4Span17_7_1,cap_adv350B4Span17_7_2,cap_adv350B4Span17_7_4,cap_adv350B4Span17_7_8,cap_adv350B4Span17_7_10,cap_adv350B4Span17_7_5,cap_adv350B4Span17_8_8,cap_adv350B4Span17_7_9,cap_adv350B4Span17_7_6,cap_adv350B4Span17_8_11]
  extra := asRow 0 0

private def leaf_adv350B4Span17_8_0 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 4416784796527632322415760130298464795551175298843911508397539316946768813498310162476845221787941807103756569005797613100729056240430062302411399467130546594437889810114827051991909465684411957834285296322909062122010077495782409212890178089398402 (-2543553851443426623/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_1 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 4408439958793403027045701837021437978242556442256045357078838240909929131324036684918324931619489402279534159572994785661082759586300307290231921358269815501900711427781247571364474456657067483897391256315870126524910500902671528249197248143900800 (-50774965092879861/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_2 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 4233910437384607214769833268332450352160850441364921078747019269766003947945067859241971928312152492443435888850900609893499959546163257869365634267297679160362104244100066237707611667019227126451277240337091103608736195219234226210478138393264258 (-1219119785196744633/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_3 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 4321100169903169262398080475485534654641958477460487860644995303445013829671141511887801930686827779195742811303645340834033916806045272778419383350922858584604286935306425510238559576415675782238832787626717056844174503430384454012899154423357570 (-1244225348117028351/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_4 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 4136177219607229928818591967747998715884076151215809940718946576347762791326307427298415016394219508970396201828808236218681857939400032597814042276567736582436206554753946114386638332929234615515656718288015195418765432596796206879911290826031362 (-2381956575151869117/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_5 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 4252925973590503274543971372540356466359254914541067150375105690937661004405166201097176128813108402948486029614229642030493668770965843966317914575328232833166606006254307631032293088460319725544660326789019057574526103497168433640422297980244098 (-2449190253645924717/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_6 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 4361911517817228218233182830604381908738983682842240917609968566471424566135005527570488189849704759833246627577172195916413228530904431666393824305137401406672802662021501709250888516694881304974021876437710790019266107288184843643704594779213953 (-50239065048654537/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_7 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 4377792357925592119056391731350226082285835756881917987596345650178953789446656422760076876008634756082828011678666559270296207687638156225446089727288168730133430766666428157456309344705981968649004932811684702141981792237395467112364070429925505 (-2521098758323209519/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_8 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 3905913698640630552737090348316313763409795196131047432958930141472380021006924283773941127536407487430385455572504531040140786355035354642684407373160531241126628811855025198192181650056780051362367141851318972085580972008644055945925596656783489 (-2491464538775715783/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_9 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 4414631027865811668307611702658650754116144430091504924380444780861622301786500997087507476541505804578242499819845276388790162674880150231582926633747698273253218820423658946096758166216173821139806694923239477103039807202031831044229883500855559 (-1271156758777329741/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_10 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 3532300552222694123225439055386903541837479781796974199520652031516790226083041345589605936908375229413403167649557138702684345543525731600757592817656954889517422899009988510909309570443187307583730610399560755743073207677717952624097699511304455 (-50711754035170107/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_11 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2878880016663233860447694214610799574571149514718953176255302222303289820816304255973516521143377682411487725950250877041339815173348638757651901084551461696071420934044255570049477370409639992292011478455444126665440541085099379638264223819268359 (-629808437685324787383/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_12 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2967315912519734648367094408170716241553410654213591833082597302144174372383631469400948579513389911611453109907885078535476767065476426324630777447903207969369251311520458232550923481484167839070784507473995347734201734594928160789800265002942729 (-31811742342144540231/6250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_13 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 2121069709543322688791066086060321330236492842211098831668196095144125573632273657695619628609094870280913333516355474698027424637712224283766202091278105943338547503360248459422640501619208504107473351264555716859506374250900030443761728285999369 (-2540755778625696267177/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_14 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 3847751187388825383422914900511201883669787035918199525118794472332053298210537169582316642788800169485359656834832134534919440512393829063001150648673678604530498014888990876604337680001513268185136069263165433612913624301847404522672713766207617 (-1240971031058426756193/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_15 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 3443096402125186587489794753839374510873025401289111479314496316894700663117213974609276151129034707440532858670168240827558183095562546100094835142215738546831969035846227071016264264170357238236479399857508660645093079542608590232948110358905095 (-1235930625947357841/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_8_16 : ReplayLeaf 89 12 := (decodeReplayLeaf 16 1858782997168955368434301972222984192802468423498996751533346701544739382578011797090982028019220738268630204502562192283480767802334504575308250791619682796418489549866678218969343113644089131869389794518033753043957393750442731154173805033849097 (-625621272276124277403/125000000000000000000:ℚ) true)

private def tree_adv350B4Span17_8 : ChartTree 89 12 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 2 true
              (.split 0 true
                (.split 1 true
                  (.split 0 false
                    (.leaf leaf_adv350B4Span17_8_0)
                    (.leaf leaf_adv350B4Span17_8_1))
                  (.leaf leaf_adv350B4Span17_8_2))
                (.leaf leaf_adv350B4Span17_8_3))
              (.leaf leaf_adv350B4Span17_8_4))
            (.leaf leaf_adv350B4Span17_8_5))
          (.leaf leaf_adv350B4Span17_8_6))
        (.split 1 false
          (.leaf leaf_adv350B4Span17_8_7)
          (.leaf leaf_adv350B4Span17_8_8)))
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350B4Span17_8_9)
          (.split 2 false
            (.leaf leaf_adv350B4Span17_8_10)
            (.leaf leaf_adv350B4Span17_8_11)))
        (.split 1 false
          (.leaf leaf_adv350B4Span17_8_12)
          (.leaf leaf_adv350B4Span17_8_13))))
    (.split 0 false
      (.leaf leaf_adv350B4Span17_8_14)
      (.split 0 true
        (.leaf leaf_adv350B4Span17_8_15)
        (.leaf leaf_adv350B4Span17_8_16)))

private def supportIndex_adv350B4Span17_8 {n : ℕ} (start : ℕ) (h : start+n≤89)
    (j : Fin n) : Fin 89 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv350B4Span17_8_through64 : ∀ j : Fin 64, ((model_adv350B4Span17_8.support (supportIndex_adv350B4Span17_8 0 (by decide) j)).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem support_adv350B4Span17_8_through89 : ∀ j : Fin 25, ((model_adv350B4Span17_8.support (supportIndex_adv350B4Span17_8 64 (by decide) j)).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem support_adv350B4Span17_8 : ∀ j, ((model_adv350B4Span17_8.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv350B4Span17_8 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv350B4Span17_8_through64 a
    rwa [hEq] at hValid
  by_cases ht89 : j.val<89
  · let a : Fin 25 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv350B4Span17_8 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv350B4Span17_8_through89 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv350B4Span17_8_0_valid : leaf_adv350B4Span17_8_0.Valid model_adv350B4Span17_8 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350B4Span17_8_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_1_valid : leaf_adv350B4Span17_8_1.Valid model_adv350B4Span17_8 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B4Span17_8_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_2_valid : leaf_adv350B4Span17_8_2.Valid model_adv350B4Span17_8 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_adv350B4Span17_8_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_3_valid : leaf_adv350B4Span17_8_3.Valid model_adv350B4Span17_8 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true) leaf_adv350B4Span17_8_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_4_valid : leaf_adv350B4Span17_8_4.Valid model_adv350B4Span17_8 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv350B4Span17_8_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_5_valid : leaf_adv350B4Span17_8_5.Valid model_adv350B4Span17_8 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B4Span17_8_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_6_valid : leaf_adv350B4Span17_8_6.Valid model_adv350B4Span17_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv350B4Span17_8_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_7_valid : leaf_adv350B4Span17_8_7.Valid model_adv350B4Span17_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_adv350B4Span17_8_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_8_valid : leaf_adv350B4Span17_8_8.Valid model_adv350B4Span17_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_adv350B4Span17_8_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_9_valid : leaf_adv350B4Span17_8_9.Valid model_adv350B4Span17_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_adv350B4Span17_8_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_10_valid : leaf_adv350B4Span17_8_10.Valid model_adv350B4Span17_8 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv350B4Span17_8_10 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_11_valid : leaf_adv350B4Span17_8_11.Valid model_adv350B4Span17_8 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv350B4Span17_8_11 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_12_valid : leaf_adv350B4Span17_8_12.Valid model_adv350B4Span17_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_adv350B4Span17_8_12 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_13_valid : leaf_adv350B4Span17_8_13.Valid model_adv350B4Span17_8 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_adv350B4Span17_8_13 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_14_valid : leaf_adv350B4Span17_8_14.Valid model_adv350B4Span17_8 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) leaf_adv350B4Span17_8_14 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_15_valid : leaf_adv350B4Span17_8_15.Valid model_adv350B4Span17_8 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B4Span17_8_15 (by decide +kernel)
private theorem leaf_adv350B4Span17_8_16_valid : leaf_adv350B4Span17_8_16.Valid model_adv350B4Span17_8 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_adv350B4Span17_8_16 (by decide +kernel)

private theorem valid_adv350B4Span17_8 : tree_adv350B4Span17_8.Valid model_adv350B4Span17_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_8_0_valid,leaf_adv350B4Span17_8_1_valid⟩,leaf_adv350B4Span17_8_2_valid⟩,leaf_adv350B4Span17_8_3_valid⟩,leaf_adv350B4Span17_8_4_valid⟩,leaf_adv350B4Span17_8_5_valid⟩,leaf_adv350B4Span17_8_6_valid⟩,⟨leaf_adv350B4Span17_8_7_valid,leaf_adv350B4Span17_8_8_valid⟩⟩,⟨⟨leaf_adv350B4Span17_8_9_valid,⟨leaf_adv350B4Span17_8_10_valid,leaf_adv350B4Span17_8_11_valid⟩⟩,⟨leaf_adv350B4Span17_8_12_valid,leaf_adv350B4Span17_8_13_valid⟩⟩⟩,⟨leaf_adv350B4Span17_8_14_valid,⟨leaf_adv350B4Span17_8_15_valid,leaf_adv350B4Span17_8_16_valid⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_8 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_8.orders model_adv350B4Span17_8.signs := by
    simpa only [model_adv350B4Span17_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_8.orders model_adv350B4Span17_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_8.orders model_adv350B4Span17_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_8.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_7_0_valid
    · exact cap_adv350B4Span17_7_3_valid
    · exact cap_adv350B4Span17_7_1_valid
    · exact cap_adv350B4Span17_7_2_valid
    · exact cap_adv350B4Span17_7_4_valid
    · exact cap_adv350B4Span17_7_8_valid
    · exact cap_adv350B4Span17_7_10_valid
    · exact cap_adv350B4Span17_7_5_valid
    · exact cap_adv350B4Span17_8_8_valid
    · exact cap_adv350B4Span17_7_9_valid
    · exact cap_adv350B4Span17_7_6_valid
    · exact cap_adv350B4Span17_8_11_valid
  have hExtra : model_adv350B4Span17_8.extra.eval (chartPoint p X)≤model_adv350B4Span17_8.extra.bound := by
    simp only [model_adv350B4Span17_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_8.signs i (model_adv350B4Span17_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_8 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_8 valid_adv350B4Span17_8
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,true,false]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_7 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_8 p ha hb X h

#print axioms solution
