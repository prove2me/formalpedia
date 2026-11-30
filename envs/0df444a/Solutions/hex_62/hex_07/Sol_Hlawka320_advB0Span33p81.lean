-- Prove2me | solution 1 for Hlawka320.advB0Span33p81
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T19:13:10.898242+00:00
-- url     : https://prove2.me/submissions/836588e4-ff14-4571-b005-5a6df85eb995

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span33N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113042854953, 10113042854956), (10226475851839, 10226475851842), (10340297320500, 10340297320503),
  (10454505610640, 10454505610643), (10569099091449, 10569099091452), (10684076151220, 10684076151223), (10799435196991, 10799435196994),
  (10915174654182, 10915174654185), (11031292966255, 11031292966258), (11147788594375, 11147788594378), (11264660017081, 11264660017084),
  (11381905729965, 11381905729968), (11499524245365, 11499524245368), (11617514092054, 11617514092057), (11735873814949, 11735873814952),
  (11854601974822, 11854601974825), (11973697148015, 11973697148018), (12093157926166, 12093157926169), (12212982915943, 12212982915946),
  (12333170738780, 12333170738783), (12453720030625, 12453720030628), (12574629441684, 12574629441687), (12695897636186, 12695897636189),
  (12817523292139, 12817523292142), (12939505101102, 12939505101105), (13061841767953, 13061841767956), (13184532010676, 13184532010679),
  (13307574560137, 13307574560140), (13430968159876, 13430968159879), (13554711565900, 13554711565903), (13678803546482, 13678803546485),
  (13803242881960, 13803242881963), (13928028364549, 13928028364552), (14053158798148, 14053158798151), (14178632998160, 14178632998163),
  (14304449791305, 14304449791308), (14430608015449, 14430608015452), (14557106519430, 14557106519433), (14683944162886, 14683944162889),
  (14811119816092, 14811119816095), (14938632359799, 14938632359802), (15066480685071, 15066480685074), (15194663693135, 15194663693138),
  (15323180295226, 15323180295229), (15452029412438, 15452029412441), (15581209975580, 15581209975583), (15710720925030, 15710720925033),
  (15840561210599, 15840561210602), (15970729791391, 15970729791394), (16101225635668, 16101225635671), (16232047720723, 16232047720726),
  (16363195032746, 16363195032749), (16494666566698, 16494666566701), (16626461326191, 16626461326194), (16758578323362, 16758578323365),
  (16891016578756, 16891016578759), (17023775121209, 17023775121212), (17156852987731, 17156852987734), (17290249223398, 17290249223401),
  (17423962881236, 17423962881239), (17557993022120, 17557993022123), (17692338714660, 17692338714663), (17826999035102, 17826999035105),
  (17961973067225, 17961973067228), (18097259902237, 18097259902240), (18232858638681, 18232858638684), (18368768382339, 18368768382342),
  (18504988246130, 18504988246133), (18641517350025, 18641517350028), (18778354820949, 18778354820952), (18915499792697, 18915499792700),
  (19052951405840, 19052951405843), (19190708807643, 19190708807646), (19328771151976, 19328771151979), (19467137599233, 19467137599236),
  (19605807316250, 19605807316253), (19744779476221, 19744779476224), (19884053258622, 19884053258625), (20023627849131, 20023627849134),
  (20163502439554, 20163502439557), (20303676227744, 20303676227747), (20444148417536, 20444148417539), (20584918218663, 20584918218666),
  (20725984846694, 20725984846697), (20867347522960, 20867347522963), (21009005474483, 21009005474486), (21150957933909, 21150957933912),
  (21293204139446, 21293204139449), (21435743334788, 21435743334791), (21578574769061, 21578574769064), (21721697696751, 21721697696754),
  (21865111377648, 21865111377651), (22008815076778, 22008815076781), (22152808064349, 22152808064352), (22297089615684, 22297089615687),
  (22441659011168, 22441659011171), (22586515536189, 22586515536192), (22731658481081, 22731658481084), (22877087141064, 22877087141067),
  (23022800816196, 23022800816199), (23168798811314, 23168798811317), (23315080435982, 23315080435985), (23461645004436, 23461645004439),
  (23608491835537, 23608491835540), (23755620252718, 23755620252721), (23903029583930, 23903029583933), (24050719161599, 24050719161602),
  (24198688322572, 24198688322575), (24346936408073, 24346936408076), (24495462763653, 24495462763656), (24644266739144, 24644266739147),
  (24793347688615, 24793347688618), (24942704970325, 24942704970328), (25092337946677, 25092337946680), (25242245984180, 25242245984183),
  (25392428453399, 25392428453402), (25542884728918, 25542884728921), (25693614189292, 25693614189295), (25844616217012, 25844616217015),
  (25995890198462, 25995890198465), (26147435523876, 26147435523879), (26299251587302, 26299251587305), (26451337786561, 26451337786564),
  (26603693523212, 26603693523215), (26756318202507, 26756318202510), (26909211233362, 26909211233365), (27062372028313, 27062372028316),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span33N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B0Span33N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span33N128 : supportGridAdverse375BLower320B0Span33N128.Valid (13/9:ℚ) (13/9:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (129/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2397743141239/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1660937809217/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12397743141239/10000000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12397743141239/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(129/40:ℚ)) ⟨12397743141239, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (1757335118807/1250000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1757335118807/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(129/40:ℚ)) ⟨1757335118807, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (129/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2519243/2150000:ℚ),(6154277/2687500:ℚ),(709413/1000000:ℚ),(2397743141239/10000000000000:ℚ),(1660937809217/10000000000000:ℚ)⟩
private def cap_adv320B0Span33p81_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(706563/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_0_valid : cap_adv320B0Span33p81_0_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p81_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_1_valid : cap_adv320B0Span33p81_0_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p81_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_2_valid : cap_adv320B0Span33p81_0_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_2) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p81_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1950115433653/2000000000000:ℚ),(11390039/100000000:ℚ),(1402143/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_3_valid : cap_adv320B0Span33p81_0_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_3) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p81_0_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(11390039/100000000:ℚ),(1588499/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_4_valid : cap_adv320B0Span33p81_0_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_4) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p81_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_5_valid : cap_adv320B0Span33p81_0_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p81_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(1588499/25000000:ℚ),(11390039/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_6_valid : cap_adv320B0Span33p81_0_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_6) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p81_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(5987939/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_7_valid : cap_adv320B0Span33p81_0_7.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_7) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p81_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(41553281/100000000:ℚ),(22795529/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_8_valid : cap_adv320B0Span33p81_0_8.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_8) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p81_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(3200791/50000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_9_valid : cap_adv320B0Span33p81_0_9.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_9) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p81_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(41553281/100000000:ℚ),(5987939/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_10_valid : cap_adv320B0Span33p81_0_10.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_10) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p81_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_11_valid : cap_adv320B0Span33p81_0_11.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_11) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p81_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(22795529/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p81_0_12_valid : cap_adv320B0Span33p81_0_12.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p81_0_12) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p81_0 : ChartReplay 128 40 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 1872828684381765221241247601901628829449818188734705458547771212251479834303144003166652176042823772752755417931474325190587231058825665258394257722913342744965628362422879698862167164822082477988280994345867676002939027184543349516734532174233513584315514881279705675629619965948396417605769260073693594182579131975864034116397972851474560670833430672380594751298089124242661088029597485761755505403626776291123582698970382163960965820139012141769584357022298244953547347548475061271156443230139117424347201137296734696180665332396742538032895712055366747592228279055564720946002911063600355083169121650345403191837554256824978960358524829343261767855857612514138171952656535030411931094898907117497642870266684861106491611640585396660074734240120082433343811906879914878215225338928453560947041024413152853229455287774904375888292264252067818267070359014413447480075057640561188615624692673495423299686413071742484382121300626789229589008076652554516056164603565326676644431503070807253954254842664039112797128369730017147229834208464 j.val
  caps := ![cap_adv320B0Span33p81_0_0,cap_adv320B0Span33p81_0_1,cap_adv320B0Span33p81_0_2,cap_adv320B0Span33p81_0_3,cap_adv320B0Span33p81_0_4,cap_adv320B0Span33p81_0_5,cap_adv320B0Span33p81_0_6,cap_adv320B0Span33p81_0_7,cap_adv320B0Span33p81_0_8,cap_adv320B0Span33p81_0_9,cap_adv320B0Span33p81_0_10,cap_adv320B0Span33p81_0_11,cap_adv320B0Span33p81_0_12]
  extra := asRow 0 0

private def leaf_adv320B0Span33p81_0_0 : ReplayLeaf 40 13 := (decodeReplayLeaf 16 3497404879175580544979071487834917026961477539388797519949324687916398303217324728233272117415005385788886654599355036194023112757620115894044854801975080745029996071138526327852437526242111500579900372791317072252581794090176996913533092917203200 (-108257770888441389/26875000000000000:ℚ) true)
private def leaf_adv320B0Span33p81_0_1 : ReplayLeaf 40 13 := (decodeReplayLeaf 16 3470587479566969525512172057294954226056002017543388279340782648030444762994055878816995858849081158944491579072547802461521534551369724434599161517897916535634273483519700931417283592131864275483333667986553976034738146486755521576527015269683456 (-85942138058765402895177/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p81_0_2 : ReplayLeaf 40 13 := (decodeReplayLeaf 16 3394637180266722863873619880585253573793629483440925290282791769548648365777796539868147935344738449607198807519690732764142547700309512079580139042026828350188531555046479997080951809333765284626349573334643597868067659171154695231574664230797440 (-84061382573493033827253/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p81_0_3 : ReplayLeaf 40 13 := (decodeReplayLeaf 16 3453472327474443890706469326735183000069673447752536975424590587833133141348836783822704539517651108090713633588706592563951350553620437425027276602195387271480853257404086448152285745714187283095607414863168381391048023709941692233285453137367297 (-85518316276983925753371/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p81_0_4 : ReplayLeaf 40 13 := (decodeReplayLeaf 16 2930459322290726366368241994871839902178297866174906458205982833310199292868768003881303979384378898210279174328363172731153970280985361479212446026682743928217313164278832600170154787314569815091667323732131901536585686530472078832278901542326400 (-36283474007397586266171/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p81_0_5 : ReplayLeaf 40 13 := (decodeReplayLeaf 16 3169155094493262217263444047046090870540300945976042307182844131719526870147170872088476011228290082088982936784373743127799128662412451471586410730180291856091418626228223110261861272596885369306078966381226670646366977260601119980085206764368002 (-78477772627761563188059/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p81_0_6 : ReplayLeaf 40 13 := (decodeReplayLeaf 16 3238064830101124403173665452502376441516355528345717052478396558595889640851320453511666113459128481438458210119532786718497459949223652733866197503179095729970808416841800944267084643164370166425418264997211008753625583046680124772425355165347970 (-20046045502521806490513/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p81_0_7 : ReplayLeaf 40 13 := (decodeReplayLeaf 16 3444279792358503453049193293584934001614595751675211391025821553792329887185168339294850108076646317837374281078715337062961892366730400661481676526631887001485621956502834056542990294578861248062749105379847446287490561151089586223644862605218057 (-10661335148315926256523/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p81_0_8 : ReplayLeaf 40 13 := (decodeReplayLeaf 16 3449288643309508314208150768013699887774157601253476079522377084890602502916196142133442134344447208283597505676674548898561382848186674293422083020610157318657330893737934319028003068414504898050228629964021894658100956304513065199833682923917440 (-85414716526536012032007/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p81_0_9 : ReplayLeaf 40 13 := (decodeReplayLeaf 16 3488660455467074578108519667143342628921105273946666325887975963491617430012446907933653837566436586492910122174929429501671874518338687660071269447128338070071690284813792870124058494726611597182868117756342104970933689290992608098733269181661322 (-43194840487260965891763/10750000000000000000000:ℚ) true)

private def tree_adv320B0Span33p81_0 : ChartTree 40 13 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 1 true
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.leaf leaf_adv320B0Span33p81_0_0)
                    (.leaf leaf_adv320B0Span33p81_0_1))
                  (.leaf leaf_adv320B0Span33p81_0_2))
                (.leaf leaf_adv320B0Span33p81_0_3))
              (.leaf leaf_adv320B0Span33p81_0_4))
            (.leaf leaf_adv320B0Span33p81_0_5))
          (.leaf leaf_adv320B0Span33p81_0_6))
        (.leaf leaf_adv320B0Span33p81_0_7))
      (.leaf leaf_adv320B0Span33p81_0_8))
    (.leaf leaf_adv320B0Span33p81_0_9)

private theorem support_adv320B0Span33p81_0 : ∀ j, ((model_adv320B0Span33p81_0.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p81_0_0_valid : leaf_adv320B0Span33p81_0_0.Valid model_adv320B0Span33p81_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p81_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B0Span33p81_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p81_0_1_valid : leaf_adv320B0Span33p81_0_1.Valid model_adv320B0Span33p81_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p81_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span33p81_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p81_0_2_valid : leaf_adv320B0Span33p81_0_2.Valid model_adv320B0Span33p81_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p81_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span33p81_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p81_0_3_valid : leaf_adv320B0Span33p81_0_3.Valid model_adv320B0Span33p81_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p81_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span33p81_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p81_0_4_valid : leaf_adv320B0Span33p81_0_4.Valid model_adv320B0Span33p81_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p81_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span33p81_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p81_0_5_valid : leaf_adv320B0Span33p81_0_5.Valid model_adv320B0Span33p81_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p81_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span33p81_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p81_0_6_valid : leaf_adv320B0Span33p81_0_6.Valid model_adv320B0Span33p81_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p81_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span33p81_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p81_0_7_valid : leaf_adv320B0Span33p81_0_7.Valid model_adv320B0Span33p81_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p81_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span33p81_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p81_0_8_valid : leaf_adv320B0Span33p81_0_8.Valid model_adv320B0Span33p81_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p81_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span33p81_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span33p81_0_9_valid : leaf_adv320B0Span33p81_0_9.Valid model_adv320B0Span33p81_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p81_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span33p81_0_9 (by decide +kernel)

private theorem valid_adv320B0Span33p81_0 : tree_adv320B0Span33p81_0.Valid model_adv320B0Span33p81_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p81_0_0_valid,leaf_adv320B0Span33p81_0_1_valid⟩,leaf_adv320B0Span33p81_0_2_valid⟩,leaf_adv320B0Span33p81_0_3_valid⟩,leaf_adv320B0Span33p81_0_4_valid⟩,leaf_adv320B0Span33p81_0_5_valid⟩,leaf_adv320B0Span33p81_0_6_valid⟩,leaf_adv320B0Span33p81_0_7_valid⟩,leaf_adv320B0Span33p81_0_8_valid⟩,leaf_adv320B0Span33p81_0_9_valid⟩

theorem middlePrimal_replay_adv320B0Span33p81_0 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p81_0.orders model_adv320B0Span33p81_0.signs := by
    simpa only [model_adv320B0Span33p81_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p81_0.orders model_adv320B0Span33p81_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p81_0.orders model_adv320B0Span33p81_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p81_0.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p81_0_0_valid
    · exact cap_adv320B0Span33p81_0_1_valid
    · exact cap_adv320B0Span33p81_0_2_valid
    · exact cap_adv320B0Span33p81_0_3_valid
    · exact cap_adv320B0Span33p81_0_4_valid
    · exact cap_adv320B0Span33p81_0_5_valid
    · exact cap_adv320B0Span33p81_0_6_valid
    · exact cap_adv320B0Span33p81_0_7_valid
    · exact cap_adv320B0Span33p81_0_8_valid
    · exact cap_adv320B0Span33p81_0_9_valid
    · exact cap_adv320B0Span33p81_0_10_valid
    · exact cap_adv320B0Span33p81_0_11_valid
    · exact cap_adv320B0Span33p81_0_12_valid
  have hExtra : model_adv320B0Span33p81_0.extra.eval (chartPoint p X)≤model_adv320B0Span33p81_0.extra.bound := by
    simp only [model_adv320B0Span33p81_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p81_0.signs i (model_adv320B0Span33p81_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p81_0 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p81_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p81_0 valid_adv320B0Span33p81_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,false,true]]]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span33p81_0 p ha hb X h

#print axioms solution
