-- Prove2me | solution 1 for Hlawka320.b0r56p124
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:30:34.359674+00:00
-- url     : https://prove2.me/submissions/01fdcf87-5a8b-4c7d-87d1-ac28367206bf

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative13d4n128 : Array (ℕ × ℕ) := #[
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

def supportGridRelative13d4n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative13d4n128[i.val]!⟩

theorem supportGridValidRelative13d4n128 : supportGridRelative13d4n128.Valid (13/9:ℚ) (13/9:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (259/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (298432403433/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1652742914329/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1548432403433/1250000000000 : ℝ) ^ (259/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1548432403433/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(259/80:ℚ)) ⟨1548432403433, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14040202141793/10000000000000 : ℝ) ^ (259/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14040202141793/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(259/80:ℚ)) ⟨14040202141793, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (259/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(15229859/12950000:ℚ),(36908901/16187500:ℚ),(709413/1000000:ℚ),(298432403433/1250000000000:ℚ),(1652742914329/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap561240_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000002629/2500000000000:ℚ),(294407/100000000:ℚ),(138357/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561240_0_valid : cap_relativeHlawka320Band0BoxCap561240_0.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561240_0) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561240_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(294407/100000000:ℚ),(294407/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561240_1_valid : cap_relativeHlawka320Band0BoxCap561240_1.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561240_1) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561240_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9972770914067/10000000000000:ℚ),(73541/25000000:ℚ),(1236367/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561240_2_valid : cap_relativeHlawka320Band0BoxCap561240_2.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561240_2) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561240_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493192728083/2500000000000:ℚ),(1236367/50000000:ℚ),(691219/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561240_3_valid : cap_relativeHlawka320Band0BoxCap561240_3.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561240_3) (p:=(259/80:ℚ)) (caps:=![⟨(11919174201/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561240_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9972770914067/10000000000000:ℚ),(1236367/50000000:ℚ),(73541/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561240_4_valid : cap_relativeHlawka320Band0BoxCap561240_4.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561240_4) (p:=(259/80:ℚ)) (caps:=![⟨(11919174201/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561240_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000002629/2500000000000:ℚ),(138357/10000000:ℚ),(294407/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561240_5_valid : cap_relativeHlawka320Band0BoxCap561240_5.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561240_5) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561240_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9945589339067/10000000000000:ℚ),(308839/12500000:ℚ),(308839/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561240_6_valid : cap_relativeHlawka320Band0BoxCap561240_6.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561240_6) (p:=(259/80:ℚ)) (caps:=![⟨(11919174201/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561240_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493192728083/2500000000000:ℚ),(691219/50000000:ℚ),(1236367/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561240_7_valid : cap_relativeHlawka320Band0BoxCap561240_7.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561240_7) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap561240 : ChartReplay 128 74 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative13d4n128 (by decide) (13/9:ℚ) 33349190696739785989689680446309068623571063783448179715432080919742712869782576415381239433292028873199633269546866251302318817316719861475178268675369090118368012238243310220816327329511483534882385816570040024345656060277167547815536693564837221733286058780429842914052985638372792849650955401728036790850454809602051990967863485927017451694199132998227058118378066873371615686606483983313066444925338349321017566937525937866447923162039258648351029117304025749630223045338301095254650840209136103016308386536659429390304483922088503950922526629108503661484612014877653135542361984334591536536507036176779974154506864220520922716730372951405643974059626188342992730256291094770469790236713244406296809293746721758023343226321409660544521421341325888662065223676607648525469624017617507030388976134478791831946708468474524317167715716779064279913314195833344988545088184985405322420683679076617716722951578116793736637497785821623031804658856045040630606135867498982219338618229428499825573280022183205011375162263472171063767032333867447833942086486241781278542346256426757706449648503376541716748927597482170684282287172749497947918653067233203618958246569190433280777353772879711713107647901680508854642925982890429287434862110036344506994457599573580501074372301774796962455924682863345183919630816578896384523849790944404505643198527630464198929671607545919905958981209713078632466159635050824030712911355844909550395762241050278045563139244104054913469484374744424776331019002322993056531980960209796267533786162872049665205773494122790803078900608399795160504076132872665738090261350174093781282164720393710138788190768570567384895765191694345091867128780593142914660409022486198160180629178030670657598343771716980552699362730763562377706463316661420357798046124065411449941032861676215667683936489696707185017940439704737589593039821236165903547371483445010894313793294519306767673807640128807536752843516 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap561240_0,cap_relativeHlawka320Band0BoxCap561240_1,cap_relativeHlawka320Band0BoxCap561240_2,cap_relativeHlawka320Band0BoxCap561240_3,cap_relativeHlawka320Band0BoxCap561240_4,cap_relativeHlawka320Band0BoxCap561240_5,cap_relativeHlawka320Band0BoxCap561240_6,cap_relativeHlawka320Band0BoxCap561240_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap561240_0 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3521230814762309375618786954093953050342803823347146170256926286697599242739853150139071416597837295801860292659398595423622895887466574506501517759890538193571597194912969852246193513834694749295103845195605373617016424858390870910818043726135425 (-525205135509996051054153/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_1 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3519029901154694951646567398843725664207000131343935651452185643367867885744829337911942199817613206995153787865597702724050326236106530687195185793814927024577900272688950200199276211080740766584358740433742891283535078751963012382014688008638593 (-524876862629308924193199/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_2 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3511097047734078118121939826759827879264327133770651610326867960256928764800211770146376429084243716243116197699353616466599088281360368155895069334927406026571581767964174540689831009803442439206460461018995497885556211797284920434972289414320257 (-65461705329803988486987/16187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_3 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3521040385647002363467411983334175129711476177683463609305808345040379376425213383941359338711282724505697114153520832514719662659599078554125295869630563445577343000871049043343902245275923436076804521451278642348660884803766552432965975055777921 (-32823545704259262427359/8093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_4 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3510471192066916393569826654844030816830317120739434492092640288053597558729055498909931383572134461061607503089723014923989313859033431943600335767057094086246029877822412420256787066537130943469711648490461873195377470211057928245546682904014977 (-65450037113968469538519/16187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_5 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3521327058173753190332388914788070547162074425941852842357471989992471824949531963363653825689248861104729008683627035582820175015424645263555645101508992150460634060325464138558284672036293893239761851437101539856663582915829724692679677663121668 (-262609740983622363579153/64750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_6 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3516287315562133095578737219708037002634773541233023747098885362456181710219455850822314453785964146370686274009630771349379481670882192526006060217590439377749357301747376728441501102232326595205602185626568487962990172045535439295412657464414468 (-524467796840333501470251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_7 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3521158195917626522448175936376038359130533422724776460088900993338294463061304002203557516740875451813695022248691609787230553273330216846636453698328766679728829925204687692817180152806273884601947137832423582906308778327283840083406182201299204 (-525194305976732289747303/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_8 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3520942605466607341375671577146286842024054594775684741408813878156419335135035044692222588620296321830171069483087335482904429068707780366942366033581047201406564684938494899183326659162459943425095410534773418075887954806154900267204487265149058 (-105032429563700220056241/25900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_9 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3515686985887722863543197425061648447039577955180258540862855928675074137049441956799616838569283217588999360477428173943659082995024756534737898540967117024017173400856874603088996020665593243108942113604192438557294073598516048119435414795264130 (-524378252840333022968199/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_10 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3521259336152168982539293981990189454534891064368831864445819866533260799078651258010636468393037450541539925086073784656438348941857283416818108958639946708652799147029641381019958019057967419709134423954074710650491772132765512776386702721552643 (-65651173803758444066199/16187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_11 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3520043699817806412393783059479539273927286193284097826019284310079912726878338005002307267248850750001175385760365117510743098030097654087297929278100803993658619441273886014024290581391627512319307072070873013234477125347391111740297398511866116 (-131257017758473205768601/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_12 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3520043699817806412393783059479539273927286193284097826019284310079912726878338005002307267248850750001175385760365117510743098030097654087297929278100803993658619441273885821959180256430308441472735086496614275519114650254837962293299343585579268 (-131257018202090516618601/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_13 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3517590756102173233885353375269651449200957926295152455766071174828483293782112820662546673027588743421349680180247729319154197989617616965659385607364465453294101839592842710476709204814603588760596310379731581703148241874672425959642160048247044 (-104932442856938369501091/25900000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_14 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3521736672216610696549735411331901979061265415070153893544546898786485138607207775567771193605528741580560923006861609528128644230159782871272786771522374025693276702927634283495360727370314785087098008434118097603303161358019010190848630415323266 (-525280588112535142195251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561240_15 : ReplayLeaf 74 8 := (decodeReplayLeaf 16 3520896163787959673136161192846907809982430792523526116364640790867727894172770916501018458567421196700778735211492424828452394792701963381374415512503501027979084376397990193317861920830221053291089262794527875320132662198225788238031918438682883 (-65644402579308924509949/16187500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap561240 : ChartTree 74 8 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band0BoxCap561240_0)
          (.leaf leaf_relativeHlawka320Band0BoxCap561240_1))
        (.leaf leaf_relativeHlawka320Band0BoxCap561240_2))
      (.split 2 false
        (.leaf leaf_relativeHlawka320Band0BoxCap561240_3)
        (.leaf leaf_relativeHlawka320Band0BoxCap561240_4)))
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap561240_5)
              (.leaf leaf_relativeHlawka320Band0BoxCap561240_6))
            (.leaf leaf_relativeHlawka320Band0BoxCap561240_7))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0BoxCap561240_8)
            (.leaf leaf_relativeHlawka320Band0BoxCap561240_9)))
        (.leaf leaf_relativeHlawka320Band0BoxCap561240_10))
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap561240_11)
              (.leaf leaf_relativeHlawka320Band0BoxCap561240_12))
            (.leaf leaf_relativeHlawka320Band0BoxCap561240_13))
          (.leaf leaf_relativeHlawka320Band0BoxCap561240_14))
        (.leaf leaf_relativeHlawka320Band0BoxCap561240_15)))

private def supportIndex_relativeHlawka320Band0BoxCap561240 {n : ℕ} (start : ℕ) (h : start+n≤74)
    (j : Fin n) : Fin 74 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap561240_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap561240.support (supportIndex_relativeHlawka320Band0BoxCap561240 0 (by decide) j)).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561240_through74 : ∀ j : Fin 10, ((model_relativeHlawka320Band0BoxCap561240.support (supportIndex_relativeHlawka320Band0BoxCap561240 64 (by decide) j)).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561240 : ∀ j, ((model_relativeHlawka320Band0BoxCap561240.support j).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561240 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561240_through64 a
    rwa [hEq] at hValid
  by_cases ht74 : j.val<74
  · let a : Fin 10 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561240 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561240_through74 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap561240_0_valid : leaf_relativeHlawka320Band0BoxCap561240_0.Valid model_relativeHlawka320Band0BoxCap561240 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561240_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_1_valid : leaf_relativeHlawka320Band0BoxCap561240_1.Valid model_relativeHlawka320Band0BoxCap561240 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561240_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_2_valid : leaf_relativeHlawka320Band0BoxCap561240_2.Valid model_relativeHlawka320Band0BoxCap561240 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561240_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_3_valid : leaf_relativeHlawka320Band0BoxCap561240_3.Valid model_relativeHlawka320Band0BoxCap561240 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561240_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_4_valid : leaf_relativeHlawka320Band0BoxCap561240_4.Valid model_relativeHlawka320Band0BoxCap561240 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561240_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_5_valid : leaf_relativeHlawka320Band0BoxCap561240_5.Valid model_relativeHlawka320Band0BoxCap561240 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561240_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_6_valid : leaf_relativeHlawka320Band0BoxCap561240_6.Valid model_relativeHlawka320Band0BoxCap561240 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561240_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_7_valid : leaf_relativeHlawka320Band0BoxCap561240_7.Valid model_relativeHlawka320Band0BoxCap561240 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561240_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_8_valid : leaf_relativeHlawka320Band0BoxCap561240_8.Valid model_relativeHlawka320Band0BoxCap561240 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap561240_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_9_valid : leaf_relativeHlawka320Band0BoxCap561240_9.Valid model_relativeHlawka320Band0BoxCap561240 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561240_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_10_valid : leaf_relativeHlawka320Band0BoxCap561240_10.Valid model_relativeHlawka320Band0BoxCap561240 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561240_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_11_valid : leaf_relativeHlawka320Band0BoxCap561240_11.Valid model_relativeHlawka320Band0BoxCap561240 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561240_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_12_valid : leaf_relativeHlawka320Band0BoxCap561240_12.Valid model_relativeHlawka320Band0BoxCap561240 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561240_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_13_valid : leaf_relativeHlawka320Band0BoxCap561240_13.Valid model_relativeHlawka320Band0BoxCap561240 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561240_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_14_valid : leaf_relativeHlawka320Band0BoxCap561240_14.Valid model_relativeHlawka320Band0BoxCap561240 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561240_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561240_15_valid : leaf_relativeHlawka320Band0BoxCap561240_15.Valid model_relativeHlawka320Band0BoxCap561240 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561240) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561240_15 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap561240 : tree_relativeHlawka320Band0BoxCap561240.Valid model_relativeHlawka320Band0BoxCap561240 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561240_0_valid,leaf_relativeHlawka320Band0BoxCap561240_1_valid⟩,leaf_relativeHlawka320Band0BoxCap561240_2_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561240_3_valid,leaf_relativeHlawka320Band0BoxCap561240_4_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561240_5_valid,leaf_relativeHlawka320Band0BoxCap561240_6_valid⟩,leaf_relativeHlawka320Band0BoxCap561240_7_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561240_8_valid,leaf_relativeHlawka320Band0BoxCap561240_9_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap561240_10_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561240_11_valid,leaf_relativeHlawka320Band0BoxCap561240_12_valid⟩,leaf_relativeHlawka320Band0BoxCap561240_13_valid⟩,leaf_relativeHlawka320Band0BoxCap561240_14_valid⟩,leaf_relativeHlawka320Band0BoxCap561240_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap561240 (p : ℝ) (hpa : (259/80 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15229859/12950000 : ℝ) (36908901/16187500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap561240.orders model_relativeHlawka320Band0BoxCap561240.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap561240,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap561240.orders model_relativeHlawka320Band0BoxCap561240.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap561240.orders model_relativeHlawka320Band0BoxCap561240.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap561240.caps j).Valid (259/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap561240_0_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_1_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_2_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_3_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_4_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_5_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_6_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap561240.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap561240.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap561240,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap561240.signs i (model_relativeHlawka320Band0BoxCap561240.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap561240 p (259/80 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridRelative13d4n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative13d4n128,support_relativeHlawka320Band0BoxCap561240,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap561240 valid_relativeHlawka320Band0BoxCap561240
private def cap_relativeHlawka320Band0BoxCap561241_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62453/100000000:ℚ),(294407/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561241_1_valid : cap_relativeHlawka320Band0BoxCap561241_1.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561241_1) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(157968891/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(157968891/1250000000000:ℚ),(11919174201/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561241_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1249637572857/1250000000000:ℚ),(13159/2500000:ℚ),(294381/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561241_2_valid : cap_relativeHlawka320Band0BoxCap561241_2.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561241_2) (p:=(259/80:ℚ)) (caps:=![⟨(157968891/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(157968891/1250000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561241_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1249637572969/1250000000000:ℚ),(13159/2500000:ℚ),(62447/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561241_3_valid : cap_relativeHlawka320Band0BoxCap561241_3.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561241_3) (p:=(259/80:ℚ)) (caps:=![⟨(157968891/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(157968891/1250000000000:ℚ),(157968891/1250000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(157968891/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561241_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1998840340991/2000000000000:ℚ),(263157/50000000:ℚ),(263157/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561241_4_valid : cap_relativeHlawka320Band0BoxCap561241_4.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561241_4) (p:=(259/80:ℚ)) (caps:=![⟨(157968891/1250000000000:ℚ),(157968891/1250000000000:ℚ)⟩,⟨(157968891/1250000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(157968891/1250000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561241_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9956528676567/10000000000000:ℚ),(319113/20000000:ℚ),(308839/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561241_9_valid : cap_relativeHlawka320Band0BoxCap561241_9.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561241_9) (p:=(259/80:ℚ)) (caps:=![⟨(11919174201/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(11919174201/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(8858733033/2000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(8858733033/2000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561241_10 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9923779076597/10000000000000:ℚ),(3345859/100000000:ℚ),(2465239/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561241_10_valid : cap_relativeHlawka320Band0BoxCap561241_10.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561241_10) (p:=(259/80:ℚ)) (caps:=![⟨(8858733033/2000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(8858733033/2000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(11919174201/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap561241_14 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000002629/2500000000000:ℚ),(138357/10000000:ℚ),(138357/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap561241_14_valid : cap_relativeHlawka320Band0BoxCap561241_14.Valid (259/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap561241_14) (p:=(259/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(112416685939/10000000000000:ℚ),(112416685939/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap561241 : ChartReplay 128 161 15 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative13d4n128 (by decide) (13/9:ℚ) 2953971575701010460227261561541792914470036160861664297859036583744898148291544453812455113214931519425189645913300743528985596015688938219218886127731896545063400259605956100334156673921810300367149537775031334531372204035497782241189750016162171257194729400126373783381532303876905345881493375821299128647293378305771150614312996213296364705506864064514386071272579095633149094599995871448753765108389326664245724078078630468796461134491483516199099778962797925425028496085465383701262393002110702079708208350805611162455878048835106754029998887634805253807985032518175695079415109261996462793667196996554864001734518695716124572546506219703497358931904192443130298617724311243592104493013236853243707539016112205836487972216929029750406794426755375519059101012053594970596203000330447493826888443735378103508257136978928061837179050950157968003620774653591906959623557238994650566378864798839301965572972007003095314808979655776334901470659714889377972511007054634520201332633780682841922620708189361926363626940356534216889451499532495461071916859079619754354364375756696568022858719347260471021050839689472251375139205281985438715957856222053465173009760824278154469790196331365350028483645761460897428992359836024575734691310108397725694630473192031994410872739619970713004323000209049060798051411010792184572334975336756346891636822255908033477514036818147725004393900764014747790853149693624872817456311325846220140166343801997359592737662612179945724307172084156216340261507783511507405021768633645247383380470173006903710727371666471289686096334002259660050698388347544119290073119379172044812506748389866019079706621377003567929294971725414277355137003281661227829703907967132129548530518013185024187441114103888161856633617462942961755818062812155299270708997586565014593751726891615427840297469657935936623056081982924281127935816268110999799134266199643286266099170023568319983284121956577341546560387845014859474313341555318570892445461151380887764608673611121583807380518948177712742668720371688224010445362975578467151635579816940095794207977085999368489652673525523224079902851214550976892921612412380047361379498841321099061687332942239930504518784728090427896863736642646584496944750668717177653120498298081717682685244432662945767095762215420003866012306571689495291417920651922061985301786927516743326095560446688161469096234824167569202626633267306178962188692619339056015664337634046947449143137021000091112083282967200245179575701509167402653639395880803459646523460383760915427881173314988388264976905868861223438576221474200792015627115289226374310220116081087834573902546584264164125439393279479657827998695701118063026246071115104837682804551823765846746937096413986611187086216905678846911881435978351950245908771068171530071797857371987708319198761586452929983437987658487523239947725045079580440268952016409916145360848202552784531875744542636602608756614086820215346372203780286253794154768301958601174226188940615777735066288399329898754793309839965357616716395630708674160805739062738094297761839341901466969266731295992853810243637540580258107713849063309361983742892323768539756039230915169700978396352499185664830427324359072520966390590714660919250243177779927157215193864679668233477245587404960148082658499624543775477867819185400534905702281427804737368947961837083547194114724123337685948956046427594584086466010433421310967671120334706385683535749775018549988357391119641504446867315267345117454390704521814778535332597887737456392066438607934697956400878535780159164810867200219082328744594182522274526344414595854206781167809634979459760445951860256320266058242909834176798275388292785319706201032399343208314777592186631113476318206320991290046669081479978168897986698097805052664932987287408978039035277556235221248771120698004027239817551384913071184858453487679666479523302289732549765948237684194588359954945704119552300788928682126043595151682078650850132163572013851554875370753240291848316219050629677709790457477580310701246850546576703208856489188608778886240755150383640594606738101087265243384195249736833553899856564025253681284439373954668428694252281779938178432072249223724493731900186155234129487319809884 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap561240_1,cap_relativeHlawka320Band0BoxCap561241_1,cap_relativeHlawka320Band0BoxCap561241_2,cap_relativeHlawka320Band0BoxCap561241_3,cap_relativeHlawka320Band0BoxCap561241_4,cap_relativeHlawka320Band0BoxCap561240_2,cap_relativeHlawka320Band0BoxCap561240_4,cap_relativeHlawka320Band0BoxCap561240_0,cap_relativeHlawka320Band0BoxCap561240_6,cap_relativeHlawka320Band0BoxCap561241_9,cap_relativeHlawka320Band0BoxCap561241_10,cap_relativeHlawka320Band0BoxCap561240_5,cap_relativeHlawka320Band0BoxCap561240_3,cap_relativeHlawka320Band0BoxCap561240_7,cap_relativeHlawka320Band0BoxCap561241_14]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap561241_0 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521775638425952546632965123271749482372718845286905165292692706677168255423192686444840816597871458339363308800379976538224062692428484775436110685374662794240399236922340063673243460062201651106342522597266316518923373280629599948112933732356352 (-525286401841238597087541/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_1 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521545748209606777640576015718535472877385636125024501042352918962833217726610492041252027568632073323307092995289983187983160073428114403428906848135465114397088844034478268057793973927178180278406922804937795172683285309316296784564793057493121 (-65656512745456774200121/16187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_2 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521402411946231103803227589039402124689864728039014732283718933622981550324036847914246204421086132675234015701177514583748215001095904532046601975087504818494298928498145433744482565543815659339512533961154253482649643871865496643370213266297090 (-525230725233958513826209/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_3 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521798533678634527379331410784342950757910020030011719367904117118437892145579905269004258420717442926809379610742789980858392962653253557019565132371056249857565565386287281346937590051455046587735952612978587760119090489403528526353617730277634 (-5252898178634273876187/1295000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_4 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521532151711427013026174969060838281064024035391732788494633919574994224464261255520727892152499437127056857381934428525642932470512825378421861437638407623665031957185549801884364584783516723611641152892534642210603524301119820633520834102563072 (-131312519430858239731101/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_5 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521381418119540034731865688610637948955631146511905185284044783570661017156698349066002921445598894494859828609372394478930973476414096965543432609510169318359115406788309093941563290870242194807612188159335223842297274524357687664939848788742273 (-525227605608740391480717/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_6 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521169969130609338916640537704297770484308779974472233874719398821378560100551915202105632421886103377729774683128118443328645255344082168754065192761578197527453114995470165105704822614154750426058990099335822777522751790898870225080967056199938 (-65649507699618761775121/16187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_7 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521734275898923549026568737286860807710074634729460733751163324015073168409243722929857100570984885689154738695066440938524690377427874582101502571561552705501393694881456879300613324380892481912373492837954022870049045526431869094785939479073026 (-525280227652391024870251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_8 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521327813534762889960151252230826161744009728846521475260362652171587136969472495676088106950537911564331226982213503757054100569126575940590547801132903602619050402382128434839797969728028891297268767557797260950324516345134752948697515296194688 (-525219606963022407954153/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_9 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521300307975227649549620770829890302776257805918177528093505396700897081874201340873677663120605684387135090750303119522983917921385598853922505975446294947267731171939931003403895037759978012952087078854352140749698869591427296611695922642374784 (-262607752867632323708049/64750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_10 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3520502594654831565127830555586185459236683679416476628159698971013277541418923834355608849413559866852656073614032904734063190426965539158925269221569862873049141412943503444632332305190451095020355779703534676986959848809088226500250121685307648 (-131274128416858661456101/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_11 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3519617389691935346293360915673504745022296331333736362880947062870062282511719279871325703752225431944662007139672414281702523107971672576245982711823758884763705655309001943249073168854345118658679433405914295195214531262013971375427294763180160 (-524964484566639152543199/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_12 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521532151711427013026174969060838281064024035391732788494633919574994224464261255520727892152499437127056857381934428525642932470512825378421881990378856659927369102559738522322174509021386207832707747851439112990829107024719174053404511591862528 (-525250075022842967278557/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_13 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521381418119540034731865688610637948955631146511905185284044783570661017156698349066002921445598894494859828609372394478930973476414096965543371466419675947225603839986403170752987954844472077991568178956491683347214217406742876186109588210847873 (-525227605176123454879749/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_14 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521171557993423928872767250482814464480709521299399479912909426142155166095987354272966296865990669156667464498998594186827111785863353356577984582522925600119911525533801617177204054440288859652713478529554895227571902718173788872579418805899522 (-525196297055821333071219/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_15 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521734145664266628479663770386015863347130215925634794597899188341534554034910851235160862674790543745414366089089195929247080959270526531397844217937669811839581388714247072790856605693070097232916852100325166968376525395035773899927852241785090 (-525280218279472384530717/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_16 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521562183823306315373341946190835512219935849722380439483222310685615424763907254726137650908933501654263707685654155634285252882763743561803333605453959132631861724278891036374058261035106357926607033517342890712606810933016049172130718028796160 (-5252545713060282669/1295000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_17 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521605135213149029709277993207942722338966682289398482324083898629961338911061154729256362922034973421103969001046938994979311127306608539796616315718339190861390244068137461028260087133165364597445752515042260874044476453632040772160680814755969 (-5252609619110379663/1295000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_18 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521176038065621006030044305019427039496263540987315832781307816224091054976322829500076673679553801736975126586985630272537316784118694253795669389690344485172939157149193871640759594441201935246245294828675462515262475841210244192583860131598594 (-65649621578073490756371/16187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_19 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521672727000076280184509393927132541849445289050605069887346340012184162050788880161272769751770590641722156270566108518014022670936564401441906820659167436922362975751942847840948315852937032583674148011849384646234653316541299959085211725992195 (-262635527104109316644567/64750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_20 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521169057488011500415026996580928831327884117348758254988227627476991283925290103810394812649269297998134660012792904903514059359935642563249947896957622499317192117584347685297387076990870466280953120759007362176532033769913336566626790969839746 (-262597959402135971330433/64750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_21 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3518303191769235962719189198058620722126120650934253897139943535412353626483492492691916150508802004552724833136891180922750704870626448011467576583569496281549214640241908784888354231065659969680783350482217999276963640209708398482807354152587520 (-524768466863304428005121/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_22 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521302600105188708920597706641879907231440315328185673370846023572315255546675224777010410926252282569049561159889939503840088678152130298123047785683869216124180304836861140199467936199640595620696400854239833624926896628638929791213585301196928 (-525215835637937715054153/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_23 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521663714761819567083005957605103708941873116778909956638449955647258762734684039937939061384088957175808512849756188665952147248214712096312208018859812142335192647198695807397062353599627668714829029055069355888219066492503051644560399292944512 (-525269711515277516970251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_24 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3520064563409840242683895659301289193878345803863166542288959659448107453381086436167793051637976271461856637392856199115489411869682970670482959373191954146459816693005045317521300055795436837645114325769087871415708681474160164364120513491898635 (-525031187230617993993199/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_25 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521312393751387024354904605110265429523860614389202450363743467771239259034480545343016314146136396113618459343239502829280456638998179900090140855596747633293264639937908432073713972516550829114923637612628448917281605806043968943985533597389067 (-525217305310822895820251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_26 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3520762126279085998333155506417929980550310891618783527597769801023676268231266885365572446894794860611464481206168726412824670298960965869154614226418102948286770293946997170527930111692742216958571908139586886677614052817337131625018080566841600 (-262567613345792294619523/64750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_27 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3520502594654831565127830555586185459236683679416476628159698971013277541418923834355608849413559866852656073614032904734063190426965539158925050584431698866568682967945743842649044964523340996221409971803579338739616911462950650980120345262821632 (-131274128723237108962351/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_28 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521795017342898241177097604791455434960149656809453543032404157563725896152465635795208926328804687777918491112892889081485754856859034635944652603999361836318618011869319040250983148685331417119114516035421732053034418390898756271095022167752832 (-525289295049114424217493/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_29 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3520642128066225551585455342529731828459943998985240860501437966285483337794162523635129416270704621776461626646728639229888834582379095958614382421666515201495466338488651110953617143238203603745088452176669060986646028032748772226607447624519936 (-164099163628891726731/40468750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_30 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3519785001695355150256141466470147116708428997361691302145028000681944513506723944319856719506727631757840212350709456451161351139654804289037632145117927788295117848551591384310074583493101219556907388916782006384710179118229517024990817806540928 (-524989493504206492020251/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_31 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521762771241851863415026708264794918427972155386844460719096293543732144856496640411825352095468299863294884254889298338510844883936566709207175956138529656685341814510421471261099755483268719176461887929567753329460028324395827226462036677234944 (-525284478911098665568949/129500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_32 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521345186837992832498823213024484586009242535974796534704436974183143064291404596233959392536483002233472235822833157453215578762948709215095174540881615191860819347879367847541141417773103824653337691197257714988700367382203947755201548268736774 (-131305548666164037716199/32375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap561241_33 : ReplayLeaf 161 15 := (decodeReplayLeaf 16 3521750424996378312949757550290925390811507553927664375280802061908387630728504971982524224606550727246851707321056280423777981437191740132495123782622002353781330632862056059970685484759254853630853826122623936721368508897503219062587738650603650 (-32830164813319790946109/8093750000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap561241 : ChartTree 161 15 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 false
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap561241_0)
                (.split 0 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap561241_1)
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap561241_2)
                    (.leaf leaf_relativeHlawka320Band0BoxCap561241_3))))
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap561241_4)
                (.split 0 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap561241_5)
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap561241_6)
                    (.leaf leaf_relativeHlawka320Band0BoxCap561241_7)))))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap561241_8)
              (.leaf leaf_relativeHlawka320Band0BoxCap561241_9)))
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap561241_10)
            (.leaf leaf_relativeHlawka320Band0BoxCap561241_11)))
        (.split 1 true
          (.split 0 false
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap561241_12)
                (.split 0 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap561241_13)
                  (.split 1 true
                    (.leaf leaf_relativeHlawka320Band0BoxCap561241_14)
                    (.leaf leaf_relativeHlawka320Band0BoxCap561241_15))))
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap561241_16)
                (.split 2 false
                  (.split 0 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap561241_17)
                    (.split 1 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap561241_18)
                      (.split 0 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap561241_19)
                        (.leaf leaf_relativeHlawka320Band0BoxCap561241_20))))
                  (.leaf leaf_relativeHlawka320Band0BoxCap561241_21))))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap561241_22)
              (.leaf leaf_relativeHlawka320Band0BoxCap561241_23)))
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0BoxCap561241_24)
            (.leaf leaf_relativeHlawka320Band0BoxCap561241_25))))
      (.split 2 true
        (.split 0 false
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap561241_26)
            (.leaf leaf_relativeHlawka320Band0BoxCap561241_27))
          (.leaf leaf_relativeHlawka320Band0BoxCap561241_28))
        (.split 2 false
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap561241_29)
            (.leaf leaf_relativeHlawka320Band0BoxCap561241_30))
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap561241_31)
            (.leaf leaf_relativeHlawka320Band0BoxCap561241_32)))))
    (.leaf leaf_relativeHlawka320Band0BoxCap561241_33)

private def supportIndex_relativeHlawka320Band0BoxCap561241 {n : ℕ} (start : ℕ) (h : start+n≤161)
    (j : Fin n) : Fin 161 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap561241_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap561241.support (supportIndex_relativeHlawka320Band0BoxCap561241 0 (by decide) j)).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561241_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap561241.support (supportIndex_relativeHlawka320Band0BoxCap561241 64 (by decide) j)).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561241_through161 : ∀ j : Fin 33, ((model_relativeHlawka320Band0BoxCap561241.support (supportIndex_relativeHlawka320Band0BoxCap561241 128 (by decide) j)).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap561241 : ∀ j, ((model_relativeHlawka320Band0BoxCap561241.support j).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561241 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561241_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561241 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561241_through128 a
    rwa [hEq] at hValid
  by_cases ht161 : j.val<161
  · let a : Fin 33 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap561241 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap561241_through161 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap561241_0_valid : leaf_relativeHlawka320Band0BoxCap561241_0.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap561241_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_1_valid : leaf_relativeHlawka320Band0BoxCap561241_1.Valid model_relativeHlawka320Band0BoxCap561241 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561241_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_2_valid : leaf_relativeHlawka320Band0BoxCap561241_2.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561241_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_3_valid : leaf_relativeHlawka320Band0BoxCap561241_3.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561241_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_4_valid : leaf_relativeHlawka320Band0BoxCap561241_4.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap561241_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_5_valid : leaf_relativeHlawka320Band0BoxCap561241_5.Valid model_relativeHlawka320Band0BoxCap561241 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561241_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_6_valid : leaf_relativeHlawka320Band0BoxCap561241_6.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561241_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_7_valid : leaf_relativeHlawka320Band0BoxCap561241_7.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561241_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_8_valid : leaf_relativeHlawka320Band0BoxCap561241_8.Valid model_relativeHlawka320Band0BoxCap561241 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap561241_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_9_valid : leaf_relativeHlawka320Band0BoxCap561241_9.Valid model_relativeHlawka320Band0BoxCap561241 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561241_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_10_valid : leaf_relativeHlawka320Band0BoxCap561241_10.Valid model_relativeHlawka320Band0BoxCap561241 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561241_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_11_valid : leaf_relativeHlawka320Band0BoxCap561241_11.Valid model_relativeHlawka320Band0BoxCap561241 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561241_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_12_valid : leaf_relativeHlawka320Band0BoxCap561241_12.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap561241_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_13_valid : leaf_relativeHlawka320Band0BoxCap561241_13.Valid model_relativeHlawka320Band0BoxCap561241 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561241_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_14_valid : leaf_relativeHlawka320Band0BoxCap561241_14.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561241_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_15_valid : leaf_relativeHlawka320Band0BoxCap561241_15.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561241_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_16_valid : leaf_relativeHlawka320Band0BoxCap561241_16.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap561241_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_17_valid : leaf_relativeHlawka320Band0BoxCap561241_17.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561241_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_18_valid : leaf_relativeHlawka320Band0BoxCap561241_18.Valid model_relativeHlawka320Band0BoxCap561241 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561241_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_19_valid : leaf_relativeHlawka320Band0BoxCap561241_19.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap561241_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_20_valid : leaf_relativeHlawka320Band0BoxCap561241_20.Valid model_relativeHlawka320Band0BoxCap561241 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561241_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_21_valid : leaf_relativeHlawka320Band0BoxCap561241_21.Valid model_relativeHlawka320Band0BoxCap561241 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap561241_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_22_valid : leaf_relativeHlawka320Band0BoxCap561241_22.Valid model_relativeHlawka320Band0BoxCap561241 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap561241_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_23_valid : leaf_relativeHlawka320Band0BoxCap561241_23.Valid model_relativeHlawka320Band0BoxCap561241 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561241_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_24_valid : leaf_relativeHlawka320Band0BoxCap561241_24.Valid model_relativeHlawka320Band0BoxCap561241 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap561241_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_25_valid : leaf_relativeHlawka320Band0BoxCap561241_25.Valid model_relativeHlawka320Band0BoxCap561241 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap561241_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_26_valid : leaf_relativeHlawka320Band0BoxCap561241_26.Valid model_relativeHlawka320Band0BoxCap561241 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap561241_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_27_valid : leaf_relativeHlawka320Band0BoxCap561241_27.Valid model_relativeHlawka320Band0BoxCap561241 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap561241_27 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_28_valid : leaf_relativeHlawka320Band0BoxCap561241_28.Valid model_relativeHlawka320Band0BoxCap561241 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561241_28 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_29_valid : leaf_relativeHlawka320Band0BoxCap561241_29.Valid model_relativeHlawka320Band0BoxCap561241 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561241_29 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_30_valid : leaf_relativeHlawka320Band0BoxCap561241_30.Valid model_relativeHlawka320Band0BoxCap561241 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561241_30 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_31_valid : leaf_relativeHlawka320Band0BoxCap561241_31.Valid model_relativeHlawka320Band0BoxCap561241 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap561241_31 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_32_valid : leaf_relativeHlawka320Band0BoxCap561241_32.Valid model_relativeHlawka320Band0BoxCap561241 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap561241_32 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap561241_33_valid : leaf_relativeHlawka320Band0BoxCap561241_33.Valid model_relativeHlawka320Band0BoxCap561241 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap561241) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap561241_33 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap561241 : tree_relativeHlawka320Band0BoxCap561241.Valid model_relativeHlawka320Band0BoxCap561241 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561241_0_valid,⟨leaf_relativeHlawka320Band0BoxCap561241_1_valid,⟨leaf_relativeHlawka320Band0BoxCap561241_2_valid,leaf_relativeHlawka320Band0BoxCap561241_3_valid⟩⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap561241_4_valid,⟨leaf_relativeHlawka320Band0BoxCap561241_5_valid,⟨leaf_relativeHlawka320Band0BoxCap561241_6_valid,leaf_relativeHlawka320Band0BoxCap561241_7_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap561241_8_valid,leaf_relativeHlawka320Band0BoxCap561241_9_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap561241_10_valid,leaf_relativeHlawka320Band0BoxCap561241_11_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561241_12_valid,⟨leaf_relativeHlawka320Band0BoxCap561241_13_valid,⟨leaf_relativeHlawka320Band0BoxCap561241_14_valid,leaf_relativeHlawka320Band0BoxCap561241_15_valid⟩⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap561241_16_valid,⟨⟨leaf_relativeHlawka320Band0BoxCap561241_17_valid,⟨leaf_relativeHlawka320Band0BoxCap561241_18_valid,⟨leaf_relativeHlawka320Band0BoxCap561241_19_valid,leaf_relativeHlawka320Band0BoxCap561241_20_valid⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap561241_21_valid⟩⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap561241_22_valid,leaf_relativeHlawka320Band0BoxCap561241_23_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap561241_24_valid,leaf_relativeHlawka320Band0BoxCap561241_25_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap561241_26_valid,leaf_relativeHlawka320Band0BoxCap561241_27_valid⟩,leaf_relativeHlawka320Band0BoxCap561241_28_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap561241_29_valid,leaf_relativeHlawka320Band0BoxCap561241_30_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap561241_31_valid,leaf_relativeHlawka320Band0BoxCap561241_32_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap561241_33_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap561241 (p : ℝ) (hpa : (259/80 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15229859/12950000 : ℝ) (36908901/16187500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap561241.orders model_relativeHlawka320Band0BoxCap561241.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap561241,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap561241.orders model_relativeHlawka320Band0BoxCap561241.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap561241.orders model_relativeHlawka320Band0BoxCap561241.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap561241.caps j).Valid (259/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap561240_1_valid
    · exact cap_relativeHlawka320Band0BoxCap561241_1_valid
    · exact cap_relativeHlawka320Band0BoxCap561241_2_valid
    · exact cap_relativeHlawka320Band0BoxCap561241_3_valid
    · exact cap_relativeHlawka320Band0BoxCap561241_4_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_2_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_4_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_0_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_6_valid
    · exact cap_relativeHlawka320Band0BoxCap561241_9_valid
    · exact cap_relativeHlawka320Band0BoxCap561241_10_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_5_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_3_valid
    · exact cap_relativeHlawka320Band0BoxCap561240_7_valid
    · exact cap_relativeHlawka320Band0BoxCap561241_14_valid
  have hExtra : model_relativeHlawka320Band0BoxCap561241.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap561241.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap561241,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap561241.signs i (model_relativeHlawka320Band0BoxCap561241.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap561241 p (259/80 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridRelative13d4n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative13d4n128,support_relativeHlawka320Band0BoxCap561241,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap561241 valid_relativeHlawka320Band0BoxCap561241
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (259/80 : ℝ)≤p) (hb : p≤(13/4 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (15229859/12950000 : ℝ) (36908901/16187500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap561240 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap561241 p ha hb X h he ht

#print axioms solution
