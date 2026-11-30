-- Prove2me | solution 1 for Hlawka320.advB0Span33p80
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T19:17:10.800451+00:00
-- url     : https://prove2.me/submissions/9744b1ca-358d-4f7c-9e98-defb7b10d953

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
private def cap_adv320B0Span33p80_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_0_0_valid : cap_adv320B0Span33p80_0_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_0_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_0_1_valid : cap_adv320B0Span33p80_0_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_0_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1950115433653/2000000000000:ℚ),(11390039/100000000:ℚ),(1402143/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_0_2_valid : cap_adv320B0Span33p80_0_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_0_2) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1950115433653/2000000000000:ℚ),(1402143/100000000:ℚ),(11390039/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_0_3_valid : cap_adv320B0Span33p80_0_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_0_3) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_0_4_valid : cap_adv320B0Span33p80_0_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_0_4) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(706563/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_0_5_valid : cap_adv320B0Span33p80_0_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_0_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(1588499/25000000:ℚ),(11390039/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_0_6_valid : cap_adv320B0Span33p80_0_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_0_6) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_0_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(11390039/100000000:ℚ),(1588499/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_0_7_valid : cap_adv320B0Span33p80_0_7.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_0_7) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(41553281/100000000:ℚ),(5987939/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_0_8_valid : cap_adv320B0Span33p80_0_8.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_0_8) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(22795529/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_0_9_valid : cap_adv320B0Span33p80_0_9.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_0_9) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_0_10_valid : cap_adv320B0Span33p80_0_10.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_0_10) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_0_11_valid : cap_adv320B0Span33p80_0_11.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_0_11) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p80_0 : ChartReplay 128 52 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 5926004943145733173626581435161692172251127570121857066175214778236683416148791680453623688180232187481248213279794933661564724436283689334265516619747351527001660041730970735156256335657615234292569506489227773380917376463941948124172468142697886716514427242272393295149836721036264565371452635168424377462617732863671329404867233412776285933133166225690017114519731499907168888304785969865782903254213732552775518003813726133419378896078983252523201507882463929061523585159761826680290291304162833039100770939313014610020664764454641113408598615524607504303728145910379921699268481477367418420768268547203723991204438744253538790476127690193893931419401309032648338569718157723946516895375093342108689885558654428846230109617689707523001452979780713104880107043864308229337538679808777203214470122258358377318460496479916993866993062968969822536982919230503216791253710353017422628539093867915833705611428851339879378822354780650716389485771453413704376553759606723094689782827652524226477789808612297306543835262266248230527335186475154008054760284040750878202526124186562176921701115143989367563911970162835657027758048716843747645680440237292528955147836902492642040975851550298373361602999481526090768098030487130493093877246778722891894842573217375788366902781246492744588422536525761496050653104162532362326861648582792969896132292304696 j.val
  caps := ![cap_adv320B0Span33p80_0_0,cap_adv320B0Span33p80_0_1,cap_adv320B0Span33p80_0_2,cap_adv320B0Span33p80_0_3,cap_adv320B0Span33p80_0_4,cap_adv320B0Span33p80_0_5,cap_adv320B0Span33p80_0_6,cap_adv320B0Span33p80_0_7,cap_adv320B0Span33p80_0_8,cap_adv320B0Span33p80_0_9,cap_adv320B0Span33p80_0_10,cap_adv320B0Span33p80_0_11]
  extra := asRow 0 0

private def leaf_adv320B0Span33p80_0_0 : ReplayLeaf 52 12 := (decodeReplayLeaf 16 3499025805762192049190692109812342475005205761382590642526502629869751406878764189409904079782551669346234064619964251202871462681026541204107137198628611042291592487872326378009620348013626422535764535906837702880663490841410848301018105293824130 (-43323177788248822191273/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_0_1 : ReplayLeaf 52 12 := (decodeReplayLeaf 16 3465208449627214341455810763965238234666058827026408555840770382393081093069098559142381903325525660348573478345486623506151364011416708833077169631643185640317708304495003775905516902670590939988882982219036386195481944795777794022087932527276162 (-21452234045847103615533/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_0_2 : ReplayLeaf 52 12 := (decodeReplayLeaf 16 3431963605043934548898174517176445413688846884945706274609877799687107727061318780249244970371002643183697255842127081560954429172743396653625231039734786553069354838940710824685181898957500698716773109928885630192894710334773888680969314665312384 (-3399427815097086442629/860000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_0_3 : ReplayLeaf 52 12 := (decodeReplayLeaf 16 3410162688137222187340435125887606962124482669008575800730138251741306533640216496590830949803925041952017228890655598887424317014748313868334170872791230193366355706093546221861515679073359367707191984178317337156012592206265992238700033057382530 (-84445840306954681276563/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_0_4 : ReplayLeaf 52 12 := (decodeReplayLeaf 16 3479893449069063491702801155035786667980167277602403047180446984264781542650423152094581784254637118198379979146029346954582141605175438007385064619832191186628779262144907358809900978650328346566451179395984621644133479675227105225197220051734658 (-43086290396563687863147/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_0_5 : ReplayLeaf 52 12 := (decodeReplayLeaf 16 3294075682492549740754560028107012831146815214613575119126151411415193696474270763958029787460370806249625510576913803391374112542683332647279864233658302771482168534642170807464654236642845794204135396410002581828123518759903797068985367952396416 (-40785588952498338211941/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_0_6 : ReplayLeaf 52 12 := (decodeReplayLeaf 16 2952269616092735117310808820119073144607875727557550042924972922349303743001834491562025181317585105433195298965369721776202544593052979806398624740588352520699109565108726812015619018212879441545871712222033864295190617362894658236863427830976642 (-45691896995522121/13437500000000000:ℚ) true)
private def leaf_adv320B0Span33p80_0_7 : ReplayLeaf 52 12 := (decodeReplayLeaf 16 3430007532591276705960002727870826119407187841240753085142956261192431274267024651204037726502181276870276470454335654668632631969047705259715050460149298473240939392960281124331539309265003495399997404927422294002559033315578018451633706319163522 (-42468629423397972236829/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_0_8 : ReplayLeaf 52 12 := (decodeReplayLeaf 16 3480728565782918715877258836293383768323600307172059838568094666964807284262061899336994917810590436216092135610403104255269499351289071847834729340379606538050878447525388823516161395995168616232516787452781200864924800535501299969101605969502338 (-86193260806793795020401/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_0_9 : ReplayLeaf 52 12 := (decodeReplayLeaf 16 3390734829007604955983814695382048934138711081000339722186015086346935202950319065417020997565971101036545092079766028639054948741810146573643495046983689251998847483104749839022536580253805670799394599874023544710477217861336245878141336562991234 (-8396474883380114752971/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_0_10 : ReplayLeaf 52 12 := (decodeReplayLeaf 16 3463446270531737784208831754961673966624404812357851984381202055268040001515834216274574757553859728474279986193399068750435173304633313517925491551670929225351497978342439643273327583008489774552935860748887076404995937384154132417004641499476098 (-85765299755160044408349/21500000000000000000000:ℚ) true)

private def tree_adv320B0Span33p80_0 : ChartTree 52 12 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.split 2 true
                  (.split 1 true
                    (.split 2 false
                      (.leaf leaf_adv320B0Span33p80_0_0)
                      (.leaf leaf_adv320B0Span33p80_0_1))
                    (.leaf leaf_adv320B0Span33p80_0_2))
                  (.leaf leaf_adv320B0Span33p80_0_3))
                (.leaf leaf_adv320B0Span33p80_0_4))
              (.leaf leaf_adv320B0Span33p80_0_5))
            (.leaf leaf_adv320B0Span33p80_0_6))
          (.leaf leaf_adv320B0Span33p80_0_7))
        (.leaf leaf_adv320B0Span33p80_0_8))
      (.leaf leaf_adv320B0Span33p80_0_9))
    (.leaf leaf_adv320B0Span33p80_0_10)

private theorem support_adv320B0Span33p80_0 : ∀ j, ((model_adv320B0Span33p80_0.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p80_0_0_valid : leaf_adv320B0Span33p80_0_0.Valid model_adv320B0Span33p80_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv320B0Span33p80_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_0_1_valid : leaf_adv320B0Span33p80_0_1.Valid model_adv320B0Span33p80_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span33p80_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_0_2_valid : leaf_adv320B0Span33p80_0_2.Valid model_adv320B0Span33p80_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span33p80_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_0_3_valid : leaf_adv320B0Span33p80_0_3.Valid model_adv320B0Span33p80_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span33p80_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_0_4_valid : leaf_adv320B0Span33p80_0_4.Valid model_adv320B0Span33p80_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span33p80_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_0_5_valid : leaf_adv320B0Span33p80_0_5.Valid model_adv320B0Span33p80_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span33p80_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_0_6_valid : leaf_adv320B0Span33p80_0_6.Valid model_adv320B0Span33p80_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span33p80_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_0_7_valid : leaf_adv320B0Span33p80_0_7.Valid model_adv320B0Span33p80_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span33p80_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_0_8_valid : leaf_adv320B0Span33p80_0_8.Valid model_adv320B0Span33p80_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span33p80_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_0_9_valid : leaf_adv320B0Span33p80_0_9.Valid model_adv320B0Span33p80_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span33p80_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_0_10_valid : leaf_adv320B0Span33p80_0_10.Valid model_adv320B0Span33p80_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span33p80_0_10 (by decide +kernel)

private theorem valid_adv320B0Span33p80_0 : tree_adv320B0Span33p80_0.Valid model_adv320B0Span33p80_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p80_0_0_valid,leaf_adv320B0Span33p80_0_1_valid⟩,leaf_adv320B0Span33p80_0_2_valid⟩,leaf_adv320B0Span33p80_0_3_valid⟩,leaf_adv320B0Span33p80_0_4_valid⟩,leaf_adv320B0Span33p80_0_5_valid⟩,leaf_adv320B0Span33p80_0_6_valid⟩,leaf_adv320B0Span33p80_0_7_valid⟩,leaf_adv320B0Span33p80_0_8_valid⟩,leaf_adv320B0Span33p80_0_9_valid⟩,leaf_adv320B0Span33p80_0_10_valid⟩

theorem middlePrimal_replay_adv320B0Span33p80_0 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p80_0.orders model_adv320B0Span33p80_0.signs := by
    simpa only [model_adv320B0Span33p80_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p80_0.orders model_adv320B0Span33p80_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p80_0.orders model_adv320B0Span33p80_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p80_0.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p80_0_0_valid
    · exact cap_adv320B0Span33p80_0_1_valid
    · exact cap_adv320B0Span33p80_0_2_valid
    · exact cap_adv320B0Span33p80_0_3_valid
    · exact cap_adv320B0Span33p80_0_4_valid
    · exact cap_adv320B0Span33p80_0_5_valid
    · exact cap_adv320B0Span33p80_0_6_valid
    · exact cap_adv320B0Span33p80_0_7_valid
    · exact cap_adv320B0Span33p80_0_8_valid
    · exact cap_adv320B0Span33p80_0_9_valid
    · exact cap_adv320B0Span33p80_0_10_valid
    · exact cap_adv320B0Span33p80_0_11_valid
  have hExtra : model_adv320B0Span33p80_0.extra.eval (chartPoint p X)≤model_adv320B0Span33p80_0.extra.bound := by
    simp only [model_adv320B0Span33p80_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p80_0.signs i (model_adv320B0Span33p80_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p80_0 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p80_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p80_0 valid_adv320B0Span33p80_0
private def cap_adv320B0Span33p80_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_1_valid : cap_adv320B0Span33p80_1_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(9471/3125000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_2_valid : cap_adv320B0Span33p80_1_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_2) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(630731/25000000:ℚ),(9471/3125000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_3_valid : cap_adv320B0Span33p80_1_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_3) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_4_valid : cap_adv320B0Span33p80_1_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_4) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_5_valid : cap_adv320B0Span33p80_1_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(630731/25000000:ℚ),(1411941/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_6_valid : cap_adv320B0Span33p80_1_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_6) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(1411941/100000000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_7_valid : cap_adv320B0Span33p80_1_7.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_7) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_17 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(5987939/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_17_valid : cap_adv320B0Span33p80_1_17.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_17) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_19 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(3200791/50000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_19_valid : cap_adv320B0Span33p80_1_19.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_19) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_20 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6659164164533/10000000000000:ℚ),(39603119/100000000:ℚ),(39603119/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_20_valid : cap_adv320B0Span33p80_1_20.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_20) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_21 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7187690964533/10000000000000:ℚ),(29032583/100000000:ℚ),(39603119/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_21_valid : cap_adv320B0Span33p80_1_21.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_21) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3954326948381/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(3954326948381/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_22 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(789021063377/1250000000000:ℚ),(10034731/20000000:ℚ),(635049/2500000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_22_valid : cap_adv320B0Span33p80_1_22.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_22) (p:=(129/40:ℚ)) (caps:=![⟨(3954326948381/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(3954326948381/10000000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_23 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(259795101089/500000000000:ℚ),(2826849/6250000:ℚ),(2826849/6250000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_23_valid : cap_adv320B0Span33p80_1_23.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_23) (p:=(129/40:ℚ)) (caps:=![⟨(3954326948381/10000000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩,⟨(3954326948381/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_24 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7187690964533/10000000000000:ℚ),(39603119/100000000:ℚ),(29032583/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_24_valid : cap_adv320B0Span33p80_1_24.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_24) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_25 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727059738377/1250000000000:ℚ),(8828943/25000000:ℚ),(10034731/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_25_valid : cap_adv320B0Span33p80_1_25.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_25) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p80_1_26 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727059738377/1250000000000:ℚ),(10034731/20000000:ℚ),(8828943/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p80_1_26_valid : cap_adv320B0Span33p80_1_26.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p80_1_26) (p:=(129/40:ℚ)) (caps:=![⟨(3954326948381/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(3954326948381/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p80_1 : ChartReplay 128 207 27 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 3267687944175067981974997386107542451130554499404207559953202874598444627957050408851414080375919414255781619218074079803274980062406705589212700765645317589213741711144427471326864540836922208938633137473987446252094189937213735370765628553260225734968421299728602651801581857432711351842749327504382323283695644185572881890423249718206139264735593394822531687793856366801215869934506746774636697521490974881225913486694959261956519892089388760793622442800027903684946285589691599936636516634290073562636619737616081415700854325729535913177072913631089768035672061012907430112488534759013315464130290624250812813641076010509637177139664765368474325181662491371810290495240865932059347380935896563912738595852348323062505620204015774090276849011064634538124388164299951469089126935914158864432370555316995731430011661904089829021424715631455363521787135597638629392046730206836885076064952972040600489020721866087331187701778657094958421908724610675848610594737598056388335188825396797506495676527803167347965641402360479678731779668643388082900473539211546650672264277106663167325259768089075171586517791873172215188149735226272321549999564185067209301366326695569108439581098942788037439546019678496386509316343005881468093577802247727097647767784989733415554370867390903583114644186379166003219534900937154209228783873074745376652425445557953790406915817338488251673434867551987441891675426268625722096383049737279461600915712048383991891902821812522195545438469764819880624311942224305912037831958727663517162770825132183349080267276769943344581169325151762827164135170766375417866101791280814353125746300398990230598559187019262305393635942322810397931659888334605134776574764131113955452574453336720900171441612500696939372066388924612061623210258952226518470754386076211987570575787443036746381588781528733557509275344519793769719739986184712588851325016099809036596791538662888249779192047573679742475446636576801696714473104098609721033250226780154717673020438951182100969420250683202627329885238510272675866134181393433243573263834737454472818821969128931350639537716910995788188360743472177397429791144974145428813247015747110321516427005674630067376852220804005993380957126358489858783241698952895634630211194318193945015997538609433679867699475436072913364177993720101510681924146099971154741647342032447990314597703845653114139625115451814042555569559828830526703988926609657308959709731097374512028091210372132488960935499409205478180124125631789163216963975582248689968035193132801263914047434703996657249464906912204816482330783443926526369691609961867236282491926576360455722572372347767188079596731120439767313991776183126745100764491494404894409522611034133581743460090106532711704043165223783319917004575582902454644462983021778267420194805946661080795958388197523755446128028363413544899456896412344497400020566165663551015182047656864032386955056706813373552848966176808945407055729471761327041085028763710693219077716278286974443062552196699541660545560577602001784708701699409166775164301849243173098863708928525047371067701571314591362176044228141416102444200796580244741247579973414987799213493905700715519228057309372855685093919593064226348159885254949421133349536644352450534988370612103210257527372558783570715585113606638169110342635372636976741377445582968421596110111942969663418255721645078448328270167733295583924379821434408633826658426443732828086787770736804202955621639776730283275168634312592845572669898016668856721601377282620020858503650130033336197551182103326014797454592914217841755931012993536474482503234407274280924986888127401513272921784758192668225566754608860084185418573967058725083765014843552757343013251648456555628335813216695241861683806239517703484063960186552952156719961037432571512316979933318902371619362617256176234805341655079756157630004266827185358711153489332054925562475261269242916819762325601791054878387185538051932447199336508271950409742030127175785134339876970106907815694936495830497731705632987539476961315325008618171468657191825106649510839589353463756191988048774930771020183737044189535663649704685369170985317473035387424350812723809916213887896221040581254225441879731618143541279958014423319760869243139672344748780867230230938210185749665331662009530415601231513520767156617951880945021426398433891923075505524830663361084989302251416469621310263803397264017674674533899247103928336844859066601986040253868770560064613138092287954939207562644883734950996470278324232237837401743965413506078882944740103251729379622687185092384295738315418926414605983896102844232288759935140389176351109092789402602196897101145916910324799568827130599856863689220950856234452867765007983132611056362714463367831166462868820436571805179754786276716197982909523395499812043383542403910927144776196009800382790835330156515576072872879030529144374011147147533649332798512247437843906164507597433632301553160132396054494035760614904083609296604914245594503194402214512482486535540648001601931599967043682953077703048789595655707797251555515313850527501158159443179585389611662151601665108355465058335128122009027125136811016192071559208817374079959887062736442531220422140473985121704943121163453158227020485660898477927938210670187119397232681812360042095306260244662547550329279333494314343637299882563994491831329546522160741795632601517737794629489041915751368860503742464593489423333755128 j.val
  caps := ![cap_adv320B0Span33p80_0_0,cap_adv320B0Span33p80_1_1,cap_adv320B0Span33p80_1_2,cap_adv320B0Span33p80_1_3,cap_adv320B0Span33p80_1_4,cap_adv320B0Span33p80_1_5,cap_adv320B0Span33p80_1_6,cap_adv320B0Span33p80_1_7,cap_adv320B0Span33p80_0_1,cap_adv320B0Span33p80_0_3,cap_adv320B0Span33p80_0_2,cap_adv320B0Span33p80_0_5,cap_adv320B0Span33p80_0_4,cap_adv320B0Span33p80_0_7,cap_adv320B0Span33p80_0_6,cap_adv320B0Span33p80_0_8,cap_adv320B0Span33p80_0_9,cap_adv320B0Span33p80_1_17,cap_adv320B0Span33p80_0_10,cap_adv320B0Span33p80_1_19,cap_adv320B0Span33p80_1_20,cap_adv320B0Span33p80_1_21,cap_adv320B0Span33p80_1_22,cap_adv320B0Span33p80_1_23,cap_adv320B0Span33p80_1_24,cap_adv320B0Span33p80_1_25,cap_adv320B0Span33p80_1_26]
  extra := asRow 0 0

private def leaf_adv320B0Span33p80_1_0 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3498437509770078753310780296477715234159505805574408738298785552846142273702442707767253205729083495279208268703755135485547029718451976722994430563325597230883702100104441152107564526877090614402592508789845517259702419051599315462015510711726208 (-86631787905803226445947/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_1 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3492374617646982576652768815875246878626930039721248033652684668271392392412036419628088673554298141586004188686443729634411808423083153385875407189786554142009682234286068992122923648657359637804238224732535524426488144280241219474152801405718658 (-86481652054351066157589/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_2 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3497582415059855959983828861496298251244512036756114153255878716200544882982132083459591825738949573716051086934413215555596958690881591271983849136068860413289860530286544534053464680792816455470773622449512019546785904149065100290267103428186240 (-86610613131113912554317/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_3 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3496303823292351474575580861731815571013318477498245351838883807572458044958183156187584920384148386909743373401695626558484499735621380473508253671124244631443714656349774449366707005440396286065377269775988079997915478061079064330234524094279808 (-3463158074032138174983/860000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_4 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3495630822679395778762882521816125722717883785790536297720605296516314160943297224136451329123953391284222217379700263723414456072583119264409647923597237491453616583037273389258958057846335877431999389215795564424003782208465188851382098148356224 (-86562286225205952201543/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_5 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3456818733030219757795205675287839019180842152073771037078863474484404361635917639739700010697015064579516129423523396953543878438486918663471796851686578753119545825512794646327899826977455860920692422585498435367244020077592252519336311259721858 (-85601181855797723958417/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_6 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3491092561637604853505340401190192128870508249052224202700125445631594121592914962103578577649751678597166966090256350791124912665104955818259592042228209951760881466959705301205585707862277867689577246359087290281325687724417177401630725321007232 (-17289981056023617826959/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_7 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3488560487344443912741532194704969224205093535458057884385366500084636609165229702594206283951916284046167611973300269989709053400189297375038744441440765996029817718704373782429695085926641206616691157859754851615791073730305588519282485646258306 (-86387203324999170543963/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_8 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3488225758229299957551115615865134014969334325200895134069503301565661683927452774001677119111766643717054641552170005037529109854184132060007277234187286182972894660108299746499144306973060415118031135975489799164713857181983714934108842100125824 (-1727578324279146357/430000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_9 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3259518775834944510537160342648748576175068013124536464385867839456676713639118580737550583192828394313627869837778649233953866049719169478030547679165448827853840926901080510640895393841012222240009992480752150332455453114042150847111185576779904 (-80715446997600237053481/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_10 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 2908902829788069397583416412513682608112086687025043031999475287269377756293438860009091866332455093461251164768321106550014589083883010522455281559910489840453261627408308751284975886245017488824780118927399423130598023008965129745903151891488898 (-72033145611249286138059/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_11 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3350460542771638403248174928945291384616637682642739575601948857951323258219460035561215551320354319838179476085890505504239550479647427071641734088277364381854741724093951387637071466344031694007222139363343335938592697807486786582943635779661958 (-82967435295905940008349/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_12 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3457888767018177333699280536932423966277414694413939240365622414856678728535201534419681927981700585621690686720225029511333362049811988153319795569774903909118437518145587098518550339982662646629357521527965947775570704329235118914640121059561746 (-42813839880380031924387/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_13 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3486114211643243945351144911571630856925329466881676354682016017063653667340645016738300306707102280434340037981044924491370547052497367136034360102131198673018190702771472278157991795726899372055392736372813861224446326778859262635483993956429954 (-86326627446256788338283/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_14 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3442882947522540130656734798874554904874036498032797697176569794374149202044498034362116692074403814545516115948585227076298885217494884734335843642115331443000956640862635440488495673236884755882218226793538840431032746446265568331238404267139202 (-21314022374920993951407/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_15 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3408552076135436492954137785962895621053756772724849995236641622862528872197521744727668741132333390725946645989621945802588760065064474760244992903962814009513709544706096450176791206472509137099734834452827224571152105136747618049727430876934274 (-84405956605666135036389/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_16 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3481173265042342735021037917817293862340066163282020093372458802052322826069059738109323733817348274247992120316030432131164778733058870523527392717799699203930718887261257688921658881807001353755919035864660765733033454416334944251946019047202950 (-86204273422482239488059/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_17 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3403242487314736941406046548599406299438957495000967083768596928069085343617111823146576550466951696311768077953963219861299443314941296221469767789528142279404546906952099464096929233717006094197402356165542042808522204610139065237455369757470850 (-21068619212947909302171/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_18 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3413770031851547892139578432021583390592119861159887948887996054014302851332417580123863619677961094664330835820241482610978839905741808660814297303064193264257388542164848604852757506641905211604431858649456761989570805299554126875049603919827476 (-42267584061968535836829/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_19 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3401260367930700363903776317316143770966178977374166025068967259497585296908477239440771642504522081596209090923748566146094241962188904812833356903530292271984065837276367665744871611791161296236871294578674693408148670839743449189565902888423956 (-84225392400090633340467/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_20 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3311807026840694873082791987960556758436787724565065824100360829809140482550513376514751586885180669793199025774458917644793164032879830863644264315631345484070115328482142288748688952488863553413989965119640691099863910068859944707057774480515202 (-43054318361020380978141/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_21 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3304596532967996568254795142419946820267041471050768190188159065619114517201375552450061946005633266631744552113438252920560403794055070752316461036353116286303075923934654807407097830518102777720325717148439276258707675872901944743363754866655362 (-10812589009498753636243/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_22 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3474710943226558398575456203081708819029285978316778255208710866483893424192972449741108341982862383186046563154694714132239379535911912048488125839608015793321907460173604789732534629930785063070376124450715145608948779072952302054937546383573122 (-86044248238196695879599/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_23 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3011943682866292962735393587781592359449814701149983952853935561042619746978467437932484015944870344200384757027274667532802854103961040788358862319973616836636699571347451471388003407568143988576367001203695026181612176435505158906777139802222722 (-21248702205624973704207/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_24 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 2101458011172036357783153953756156606165169772360047239073553926795399544715169110994455074841940220375756348056085447478902940569600998914990992553374877796930212923637484949822800176643369884204243097057205517214670829685961683800783777750663298 (-43099800003379299884799/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_25 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 3477459363331748387519919867227056167720032147821708878201361072814130564868608929124231477965917398303665499506653848899847679544562433495140591499446244786328627322603329705620113111103156004891338074579808067209533414059055299306364056543096962 (-4305615421530656771727/1075000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_26 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 2409851933548327883373638155689933453898230395932829241903147573039100407178992049354441186838294041396721620657595737631785056099958235366472374218007923955309970620772761163172980693120230995116622689741765917420387392883317232836596455496753282 (-43283950409967196056117/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_27 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 2691042024042076748560432687951589325867696263015376506090083133923278766035312249768577733326920159222734192038876462674159169648298350727162147973992029994322583916270181203508572194484567259587202022506345916900034322457542368320754270076719234 (-83134428267304407017927/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_28 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 2788603462307012810313480619882623041523467461515090158446897354063128838401428967108866385176740874744296125935538977318099521635406851869347343760099857288091345466283456866011158552705157587521521584728684834567147130320506812231597551391133952 (-1991397692560914312513/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_29 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 2612809648896039657871106420227124714818518637844043607915845017969693414569976609267720458429031668790820227137189664667277073181032779728672112781252318990054642569895936534120828057091316135840147220699394961952809906707078038653150752547328256 (-42981489852991671491171/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_30 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 2670448434498617452026596704557725059467826424923511502026270937483534766573955931138027664914729064525792753142845541172467975964344416927888023503963754220034775577757129034128250205895425658959955965004215781079233368468053444492001642246262914 (-10710693869098313749761/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_31 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 2545609217112956402562673218813897812102167646110936993408052219834895284929926009316072394528386583233198927723042203062814261941440620114163364220593332978936428882121194095137915177667407711186850047795284985120643029024538418266021849491362048 (-85306935966943533966411/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_32 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 647686616898254363030144971687952283213343879338403292709182150410455383577246898332479512625061807533796839481348643354592969650303421990158452419313497510896562833887537543984326211547853660917380433032143246907006366933989188237247006514704640 (-4282781877355767736267/1075000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_33 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 2691717577254307794928935432019445604854178172153379482683339957929216971190348471364224599762803205787995398226204918400044907211362259157965673892084931291734855060272431217454498696014749027814570340285314663094303066966438540757043205468803202 (-86619753144080956479599/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_34 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 2964042516512611799524659385507714511253014452164191200684005616902321536782851034265313642372428614031442969314775581821333090898731213288919001154040131908081709207513950553594742783992181255057225449525045104117310210678984035696766487826862210 (-85827419224021610247617/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_35 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 1128622757959960670747580476020294707259115735629230193391183930865139000942790554998011126513284150000812164780325502134456182552388432507351166805476268636963097716300782159772279444747663418537239887499088780838282239423353894263955314981376271 (-86518641547411611743483/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_36 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 1284106398487803373891980742983459603892996563624553896284840751548476775632564576794214860592097409389667300606070395451153944989894927661849174081048608967911450980181844931559809689385103258008720145594479253970550362264521757825740579153850639 (-85262072060145303318309/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_37 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 2574258080654511340914815063905408603662407582332093505624931734008330778429315305396027755729959744362147661466517775236758143260065327441604336040016406757971062919246275581862396540343649827284617935306355154095995020761748252403966110127931522 (-8592645399612258349919/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_1_38 : ReplayLeaf 207 27 := (decodeReplayLeaf 16 2574258080654511340914815063905408603662407582332093505624931734008330778429315305396027755729959744362147661466517775236758143260065327441606182424461695480734208072386703486723814363011036406302582927331765897216612942033699480121902059364847744 (-2148161352674662131503/537500000000000000000:ℚ) true)

private def tree_adv320B0Span33p80_1 : ChartTree 207 27 :=
  .split 1 false
    (.split 2 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.split 2 true
                      (.split 1 true
                        (.split 2 false
                          (.split 1 false
                            (.split 2 true
                              (.leaf leaf_adv320B0Span33p80_1_0)
                              (.leaf leaf_adv320B0Span33p80_1_1))
                            (.leaf leaf_adv320B0Span33p80_1_2))
                          (.leaf leaf_adv320B0Span33p80_1_3))
                        (.leaf leaf_adv320B0Span33p80_1_4))
                      (.leaf leaf_adv320B0Span33p80_1_5))
                    (.leaf leaf_adv320B0Span33p80_1_6))
                  (.leaf leaf_adv320B0Span33p80_1_7))
                (.leaf leaf_adv320B0Span33p80_1_8))
              (.leaf leaf_adv320B0Span33p80_1_9))
            (.leaf leaf_adv320B0Span33p80_1_10))
          (.leaf leaf_adv320B0Span33p80_1_11))
        (.leaf leaf_adv320B0Span33p80_1_12))
      (.split 2 true
        (.leaf leaf_adv320B0Span33p80_1_13)
        (.split 1 true
          (.leaf leaf_adv320B0Span33p80_1_14)
          (.leaf leaf_adv320B0Span33p80_1_15))))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv320B0Span33p80_1_16)
          (.leaf leaf_adv320B0Span33p80_1_17))
        (.split 2 true
          (.leaf leaf_adv320B0Span33p80_1_18)
          (.leaf leaf_adv320B0Span33p80_1_19)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv320B0Span33p80_1_20)
          (.leaf leaf_adv320B0Span33p80_1_21))
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.leaf leaf_adv320B0Span33p80_1_22)
                (.split 2 true
                  (.leaf leaf_adv320B0Span33p80_1_23)
                  (.leaf leaf_adv320B0Span33p80_1_24)))
              (.split 2 true
                (.leaf leaf_adv320B0Span33p80_1_25)
                (.leaf leaf_adv320B0Span33p80_1_26)))
            (.leaf leaf_adv320B0Span33p80_1_27))
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 false
                  (.leaf leaf_adv320B0Span33p80_1_28)
                  (.leaf leaf_adv320B0Span33p80_1_29))
                (.split 1 false
                  (.leaf leaf_adv320B0Span33p80_1_30)
                  (.split 2 true
                    (.leaf leaf_adv320B0Span33p80_1_31)
                    (.leaf leaf_adv320B0Span33p80_1_32))))
              (.split 2 false
                (.leaf leaf_adv320B0Span33p80_1_33)
                (.split 1 false
                  (.leaf leaf_adv320B0Span33p80_1_34)
                  (.split 1 true
                    (.leaf leaf_adv320B0Span33p80_1_35)
                    (.leaf leaf_adv320B0Span33p80_1_36)))))
            (.split 0 false
              (.leaf leaf_adv320B0Span33p80_1_37)
              (.leaf leaf_adv320B0Span33p80_1_38))))))

private def supportIndex_adv320B0Span33p80_1 {n : ℕ} (start : ℕ) (h : start+n≤207)
    (j : Fin n) : Fin 207 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B0Span33p80_1_through64 : ∀ j : Fin 64, ((model_adv320B0Span33p80_1.support (supportIndex_adv320B0Span33p80_1 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span33p80_1_through128 : ∀ j : Fin 64, ((model_adv320B0Span33p80_1.support (supportIndex_adv320B0Span33p80_1 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span33p80_1_through192 : ∀ j : Fin 64, ((model_adv320B0Span33p80_1.support (supportIndex_adv320B0Span33p80_1 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span33p80_1_through207 : ∀ j : Fin 15, ((model_adv320B0Span33p80_1.support (supportIndex_adv320B0Span33p80_1 192 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span33p80_1 : ∀ j, ((model_adv320B0Span33p80_1.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B0Span33p80_1 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B0Span33p80_1_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B0Span33p80_1 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B0Span33p80_1_through128 a
    rwa [hEq] at hValid
  by_cases ht192 : j.val<192
  · let a : Fin 64 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B0Span33p80_1 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B0Span33p80_1_through192 a
    rwa [hEq] at hValid
  by_cases ht207 : j.val<207
  · let a : Fin 15 := ⟨j.val-192,by omega⟩
    have hEq : supportIndex_adv320B0Span33p80_1 192 (by decide) a=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have hValid := support_adv320B0Span33p80_1_through207 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B0Span33p80_1_0_valid : leaf_adv320B0Span33p80_1_0.Valid model_adv320B0Span33p80_1 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv320B0Span33p80_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_1_valid : leaf_adv320B0Span33p80_1_1.Valid model_adv320B0Span33p80_1 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span33p80_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_2_valid : leaf_adv320B0Span33p80_1_2.Valid model_adv320B0Span33p80_1 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span33p80_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_3_valid : leaf_adv320B0Span33p80_1_3.Valid model_adv320B0Span33p80_1 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span33p80_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_4_valid : leaf_adv320B0Span33p80_1_4.Valid model_adv320B0Span33p80_1 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span33p80_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_5_valid : leaf_adv320B0Span33p80_1_5.Valid model_adv320B0Span33p80_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span33p80_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_6_valid : leaf_adv320B0Span33p80_1_6.Valid model_adv320B0Span33p80_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span33p80_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_7_valid : leaf_adv320B0Span33p80_1_7.Valid model_adv320B0Span33p80_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span33p80_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_8_valid : leaf_adv320B0Span33p80_1_8.Valid model_adv320B0Span33p80_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span33p80_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_9_valid : leaf_adv320B0Span33p80_1_9.Valid model_adv320B0Span33p80_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span33p80_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_10_valid : leaf_adv320B0Span33p80_1_10.Valid model_adv320B0Span33p80_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span33p80_1_10 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_11_valid : leaf_adv320B0Span33p80_1_11.Valid model_adv320B0Span33p80_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span33p80_1_11 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_12_valid : leaf_adv320B0Span33p80_1_12.Valid model_adv320B0Span33p80_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B0Span33p80_1_12 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_13_valid : leaf_adv320B0Span33p80_1_13.Valid model_adv320B0Span33p80_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span33p80_1_13 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_14_valid : leaf_adv320B0Span33p80_1_14.Valid model_adv320B0Span33p80_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B0Span33p80_1_14 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_15_valid : leaf_adv320B0Span33p80_1_15.Valid model_adv320B0Span33p80_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv320B0Span33p80_1_15 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_16_valid : leaf_adv320B0Span33p80_1_16.Valid model_adv320B0Span33p80_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv320B0Span33p80_1_16 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_17_valid : leaf_adv320B0Span33p80_1_17.Valid model_adv320B0Span33p80_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span33p80_1_17 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_18_valid : leaf_adv320B0Span33p80_1_18.Valid model_adv320B0Span33p80_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv320B0Span33p80_1_18 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_19_valid : leaf_adv320B0Span33p80_1_19.Valid model_adv320B0Span33p80_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span33p80_1_19 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_20_valid : leaf_adv320B0Span33p80_1_20.Valid model_adv320B0Span33p80_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B0Span33p80_1_20 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_21_valid : leaf_adv320B0Span33p80_1_21.Valid model_adv320B0Span33p80_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span33p80_1_21 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_22_valid : leaf_adv320B0Span33p80_1_22.Valid model_adv320B0Span33p80_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B0Span33p80_1_22 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_23_valid : leaf_adv320B0Span33p80_1_23.Valid model_adv320B0Span33p80_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span33p80_1_23 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_24_valid : leaf_adv320B0Span33p80_1_24.Valid model_adv320B0Span33p80_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_adv320B0Span33p80_1_24 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_25_valid : leaf_adv320B0Span33p80_1_25.Valid model_adv320B0Span33p80_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 true false) leaf_adv320B0Span33p80_1_25 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_26_valid : leaf_adv320B0Span33p80_1_26.Valid model_adv320B0Span33p80_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 true true) leaf_adv320B0Span33p80_1_26 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_27_valid : leaf_adv320B0Span33p80_1_27.Valid model_adv320B0Span33p80_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span33p80_1_27 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_28_valid : leaf_adv320B0Span33p80_1_28.Valid model_adv320B0Span33p80_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_adv320B0Span33p80_1_28 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_29_valid : leaf_adv320B0Span33p80_1_29.Valid model_adv320B0Span33p80_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span33p80_1_29 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_30_valid : leaf_adv320B0Span33p80_1_30.Valid model_adv320B0Span33p80_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span33p80_1_30 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_31_valid : leaf_adv320B0Span33p80_1_31.Valid model_adv320B0Span33p80_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv320B0Span33p80_1_31 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_32_valid : leaf_adv320B0Span33p80_1_32.Valid model_adv320B0Span33p80_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true true) leaf_adv320B0Span33p80_1_32 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_33_valid : leaf_adv320B0Span33p80_1_33.Valid model_adv320B0Span33p80_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span33p80_1_33 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_34_valid : leaf_adv320B0Span33p80_1_34.Valid model_adv320B0Span33p80_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span33p80_1_34 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_35_valid : leaf_adv320B0Span33p80_1_35.Valid model_adv320B0Span33p80_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span33p80_1_35 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_36_valid : leaf_adv320B0Span33p80_1_36.Valid model_adv320B0Span33p80_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true) leaf_adv320B0Span33p80_1_36 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_37_valid : leaf_adv320B0Span33p80_1_37.Valid model_adv320B0Span33p80_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_adv320B0Span33p80_1_37 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_1_38_valid : leaf_adv320B0Span33p80_1_38.Valid model_adv320B0Span33p80_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true) leaf_adv320B0Span33p80_1_38 (by decide +kernel)

private theorem valid_adv320B0Span33p80_1 : tree_adv320B0Span33p80_1.Valid model_adv320B0Span33p80_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p80_1_0_valid,leaf_adv320B0Span33p80_1_1_valid⟩,leaf_adv320B0Span33p80_1_2_valid⟩,leaf_adv320B0Span33p80_1_3_valid⟩,leaf_adv320B0Span33p80_1_4_valid⟩,leaf_adv320B0Span33p80_1_5_valid⟩,leaf_adv320B0Span33p80_1_6_valid⟩,leaf_adv320B0Span33p80_1_7_valid⟩,leaf_adv320B0Span33p80_1_8_valid⟩,leaf_adv320B0Span33p80_1_9_valid⟩,leaf_adv320B0Span33p80_1_10_valid⟩,leaf_adv320B0Span33p80_1_11_valid⟩,leaf_adv320B0Span33p80_1_12_valid⟩,⟨leaf_adv320B0Span33p80_1_13_valid,⟨leaf_adv320B0Span33p80_1_14_valid,leaf_adv320B0Span33p80_1_15_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span33p80_1_16_valid,leaf_adv320B0Span33p80_1_17_valid⟩,⟨leaf_adv320B0Span33p80_1_18_valid,leaf_adv320B0Span33p80_1_19_valid⟩⟩,⟨⟨leaf_adv320B0Span33p80_1_20_valid,leaf_adv320B0Span33p80_1_21_valid⟩,⟨⟨⟨⟨leaf_adv320B0Span33p80_1_22_valid,⟨leaf_adv320B0Span33p80_1_23_valid,leaf_adv320B0Span33p80_1_24_valid⟩⟩,⟨leaf_adv320B0Span33p80_1_25_valid,leaf_adv320B0Span33p80_1_26_valid⟩⟩,leaf_adv320B0Span33p80_1_27_valid⟩,⟨⟨⟨⟨leaf_adv320B0Span33p80_1_28_valid,leaf_adv320B0Span33p80_1_29_valid⟩,⟨leaf_adv320B0Span33p80_1_30_valid,⟨leaf_adv320B0Span33p80_1_31_valid,leaf_adv320B0Span33p80_1_32_valid⟩⟩⟩,⟨leaf_adv320B0Span33p80_1_33_valid,⟨leaf_adv320B0Span33p80_1_34_valid,⟨leaf_adv320B0Span33p80_1_35_valid,leaf_adv320B0Span33p80_1_36_valid⟩⟩⟩⟩,⟨leaf_adv320B0Span33p80_1_37_valid,leaf_adv320B0Span33p80_1_38_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span33p80_1 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p80_1.orders model_adv320B0Span33p80_1.signs := by
    simpa only [model_adv320B0Span33p80_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p80_1.orders model_adv320B0Span33p80_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p80_1.orders model_adv320B0Span33p80_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p80_1.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p80_0_0_valid
    · exact cap_adv320B0Span33p80_1_1_valid
    · exact cap_adv320B0Span33p80_1_2_valid
    · exact cap_adv320B0Span33p80_1_3_valid
    · exact cap_adv320B0Span33p80_1_4_valid
    · exact cap_adv320B0Span33p80_1_5_valid
    · exact cap_adv320B0Span33p80_1_6_valid
    · exact cap_adv320B0Span33p80_1_7_valid
    · exact cap_adv320B0Span33p80_0_1_valid
    · exact cap_adv320B0Span33p80_0_3_valid
    · exact cap_adv320B0Span33p80_0_2_valid
    · exact cap_adv320B0Span33p80_0_5_valid
    · exact cap_adv320B0Span33p80_0_4_valid
    · exact cap_adv320B0Span33p80_0_7_valid
    · exact cap_adv320B0Span33p80_0_6_valid
    · exact cap_adv320B0Span33p80_0_8_valid
    · exact cap_adv320B0Span33p80_0_9_valid
    · exact cap_adv320B0Span33p80_1_17_valid
    · exact cap_adv320B0Span33p80_0_10_valid
    · exact cap_adv320B0Span33p80_1_19_valid
    · exact cap_adv320B0Span33p80_1_20_valid
    · exact cap_adv320B0Span33p80_1_21_valid
    · exact cap_adv320B0Span33p80_1_22_valid
    · exact cap_adv320B0Span33p80_1_23_valid
    · exact cap_adv320B0Span33p80_1_24_valid
    · exact cap_adv320B0Span33p80_1_25_valid
    · exact cap_adv320B0Span33p80_1_26_valid
  have hExtra : model_adv320B0Span33p80_1.extra.eval (chartPoint p X)≤model_adv320B0Span33p80_1.extra.bound := by
    simp only [model_adv320B0Span33p80_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p80_1.signs i (model_adv320B0Span33p80_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p80_1 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p80_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p80_1 valid_adv320B0Span33p80_1
private def model_adv320B0Span33p80_2 : ChartReplay 128 31 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 8815308175684144617775823192506771893678238267727480494872060924710186494961100208754225304454796106171494547361239653600918154693498668094240319598133610095140511770332040737783621611283133733404612686961695167489858079170592751223505324048626571142530195192049541383460611695158272677102098852139942442387248250555904551104931155403370310752999537338310914169372780413543802481529692039639692561897338147961610355253305762575345039688025054076600583695891038747466318069757766665585160214627183210923625360096440181483955086861479455678836363252591193812686300120428540121220236283997384325209850782385058472437597669624280828045193675704402367444561931645505444379245043897824081201392376390748536155869558115315217320699951765137475771920131199427219034498420669799112699179346695318882936089439077 j.val
  caps := ![cap_adv320B0Span33p80_0_0,cap_adv320B0Span33p80_0_4,cap_adv320B0Span33p80_0_6,cap_adv320B0Span33p80_0_8,cap_adv320B0Span33p80_0_9,cap_adv320B0Span33p80_0_10]
  extra := asRow 0 0

private def leaf_adv320B0Span33p80_2_0 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3497680273381044672247645099714401985537078598646629606547223760839890602485547267738297643135315276724932701442585606545858601224025248680886460372703143668163341626839285742493546394582265081545902530909404457442737001106566120032481610266390784 (-866130371763534052107/215000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_2_1 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3433987008814206089377845800030151650199868315117871635183763104351583305619307711221377311146381787281932701721128648530543029441121129254146324253924729985102758886895377326068926609291468061446823098311952373859722535476742957328246509308584192 (-42517900609559544194847/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_2_2 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3212703141393390735871373765853224313008117457145687939497026251786506257400698341176337789700800263337688261222173362633868697627895593540659029521526145484485615186799635807517664846881020702514208940405290374075178568196984616364887200272404608 (-79556150343483731470401/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_2_3 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3005297625996565546603485791747286654985611521994448133103998111607115524699046966317353861887454911503624171807316170973607630194753982887144913477707886218744430116277133440998706272556685208760708299061437281872577837654689228019417822461841538 (-1488403363832763411/430000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_2_4 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3160811533058670824607809609448362213995657238040409917336243146167155303283527157628656175855062333721262272946274643337983075086987072940243274151457059555266381467228371470403211780314361572836074435074298574298695528772663452309312039485051010 (-39135579389343387908829/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_2_5 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 2997989013333364112910704183786589657256461114923168453523439066624684532076022395233135537643283925094810553696533237844837712684913818007009882833389310000818002962105517705305563446625800203642587537925906441828340487453008832430989405500948610 (-74239185776490831511941/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_2_6 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3414321679811211621669910929232603436914663810439582024815547264986429769812350799294087470161525538419932640592505712863123905588162050323562940817242275144197261665908898862414596800093485815515612239049973942466055915298769894243801348898586754 (-21137207229683171839671/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p80_2_7 : ReplayLeaf 31 6 := (decodeReplayLeaf 16 3388164465725318090027804949701017651216366686511510149612134310145329641372339296896431408005738316029062183774901707428603373552905199599502245953195263308492689567245829283062130321559244362274420219607788850705240087363138517417020217727324294 (-83901097720222909058349/21500000000000000000000:ℚ) true)

private def tree_adv320B0Span33p80_2 : ChartTree 31 6 :=
  .split 1 true
    (.split 1 false
      (.split 2 true
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.leaf leaf_adv320B0Span33p80_2_0)
                (.leaf leaf_adv320B0Span33p80_2_1))
              (.leaf leaf_adv320B0Span33p80_2_2))
            (.leaf leaf_adv320B0Span33p80_2_3))
          (.leaf leaf_adv320B0Span33p80_2_4))
        (.leaf leaf_adv320B0Span33p80_2_5))
      (.leaf leaf_adv320B0Span33p80_2_6))
    (.leaf leaf_adv320B0Span33p80_2_7)

private theorem support_adv320B0Span33p80_2 : ∀ j, ((model_adv320B0Span33p80_2.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p80_2_0_valid : leaf_adv320B0Span33p80_2_0.Valid model_adv320B0Span33p80_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false) leaf_adv320B0Span33p80_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_2_1_valid : leaf_adv320B0Span33p80_2_1.Valid model_adv320B0Span33p80_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span33p80_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_2_2_valid : leaf_adv320B0Span33p80_2_2.Valid model_adv320B0Span33p80_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span33p80_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_2_3_valid : leaf_adv320B0Span33p80_2_3.Valid model_adv320B0Span33p80_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span33p80_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_2_4_valid : leaf_adv320B0Span33p80_2_4.Valid model_adv320B0Span33p80_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span33p80_2_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_2_5_valid : leaf_adv320B0Span33p80_2_5.Valid model_adv320B0Span33p80_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span33p80_2_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_2_6_valid : leaf_adv320B0Span33p80_2_6.Valid model_adv320B0Span33p80_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span33p80_2_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p80_2_7_valid : leaf_adv320B0Span33p80_2_7.Valid model_adv320B0Span33p80_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p80_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span33p80_2_7 (by decide +kernel)

private theorem valid_adv320B0Span33p80_2 : tree_adv320B0Span33p80_2.Valid model_adv320B0Span33p80_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p80_2_0_valid,leaf_adv320B0Span33p80_2_1_valid⟩,leaf_adv320B0Span33p80_2_2_valid⟩,leaf_adv320B0Span33p80_2_3_valid⟩,leaf_adv320B0Span33p80_2_4_valid⟩,leaf_adv320B0Span33p80_2_5_valid⟩,leaf_adv320B0Span33p80_2_6_valid⟩,leaf_adv320B0Span33p80_2_7_valid⟩

theorem middlePrimal_replay_adv320B0Span33p80_2 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p80_2.orders model_adv320B0Span33p80_2.signs := by
    simpa only [model_adv320B0Span33p80_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p80_2.orders model_adv320B0Span33p80_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p80_2.orders model_adv320B0Span33p80_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p80_2.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p80_0_0_valid
    · exact cap_adv320B0Span33p80_0_4_valid
    · exact cap_adv320B0Span33p80_0_6_valid
    · exact cap_adv320B0Span33p80_0_8_valid
    · exact cap_adv320B0Span33p80_0_9_valid
    · exact cap_adv320B0Span33p80_0_10_valid
  have hExtra : model_adv320B0Span33p80_2.extra.eval (chartPoint p X)≤model_adv320B0Span33p80_2.extra.bound := by
    simp only [model_adv320B0Span33p80_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p80_2.signs i (model_adv320B0Span33p80_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p80_2 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p80_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p80_2 valid_adv320B0Span33p80_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]]]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span33p80_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span33p80_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span33p80_2 p ha hb X h

#print axioms solution
