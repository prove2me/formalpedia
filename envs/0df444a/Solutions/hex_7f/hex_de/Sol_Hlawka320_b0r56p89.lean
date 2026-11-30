-- Prove2me | solution 1 for Hlawka320.b0r56p89
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:28:35.627042+00:00
-- url     : https://prove2.me/submissions/5ae0c785-8f31-4c4f-868e-f029dbaf062d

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
private def cap_relativeHlawka320Band0BoxCap560890_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560890_0_valid : cap_relativeHlawka320Band0BoxCap560890_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560890_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560890_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560890_1_valid : cap_relativeHlawka320Band0BoxCap560890_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560890_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560890_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(630731/25000000:ℚ),(1411941/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560890_2_valid : cap_relativeHlawka320Band0BoxCap560890_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560890_2) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560890_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560890_3_valid : cap_relativeHlawka320Band0BoxCap560890_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560890_3) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560890_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(1411941/100000000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560890_4_valid : cap_relativeHlawka320Band0BoxCap560890_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560890_4) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560890_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(630731/25000000:ℚ),(9471/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560890_5_valid : cap_relativeHlawka320Band0BoxCap560890_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560890_5) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560890_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2486139936457/2500000000000:ℚ),(252081/10000000:ℚ),(252081/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560890_6_valid : cap_relativeHlawka320Band0BoxCap560890_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560890_6) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560890_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560890_7_valid : cap_relativeHlawka320Band0BoxCap560890_7.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560890_7) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560890_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(9471/3125000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560890_8_valid : cap_relativeHlawka320Band0BoxCap560890_8.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560890_8) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560890 : ChartReplay 128 80 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative13d4n128 (by decide) (13/9:ℚ) 7182254993796882554053732733866659679364114382280812684130350666980862268147356324395489905637656020971576467098141371321048584469948678933686581160726493618455080337817690676399403296710853528643665737654886207134880181797027252891034026453132609934913546925861566029351267207134473146653700057199026428378383488093534328249221648573988515274776425385617885704461254435473673234124534792142024914638481363831055790195616281207752508531223101798546849890781349075830771310936149505966230004619929053562349523537088445721943650772406585341423204007195640372844585621058683354272964485901226358129768105741508515696897888210221697754529958949597453975417244787591219728298774854209945449152805634250701003306912164065477103504603700374203720862601719288720210151620438131631568543509516270295982294825219704369792308192795121049826237027659253446378255933836417492540514747315526746928806972949075772140107758352521694792918948519188534197609450378408016842470602123657008738597633464335287380616377585543282610332529343099712075071013718848254098493361155875991137700958341053372527386380830974336827127630187597647222241678148709743935929998677204405586912052361684942448598744381038678497078250175739601911869747203237717294696708499206140865482447147861412365779247931733140311695645055965458558317678042623689248139762427026793076675108653407219067182058431924699700478895814374387773283890577180903722879269821311246124537539603708947512794500562499530685804496111906964134526111927791828264003711408622375365198883303797219504208611344399325753710185845660547170027050152666471909940282927269243964954301818506437440584415708281799322591636758470556764230565161835775258025856263778369422326739108636444855147583203635072083349980799688436527477684029312081020440979018292873316192072992934464549293566874830356794964977114916928823765425698752821275288103790290638516516673455772396475600265860693273500338693119539499557937621541145386566463944290094816916155657236822681157417012801383043382734214927964812295451042285035143215871756194002030173080689655213238705 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560890_0,cap_relativeHlawka320Band0BoxCap560890_1,cap_relativeHlawka320Band0BoxCap560890_2,cap_relativeHlawka320Band0BoxCap560890_3,cap_relativeHlawka320Band0BoxCap560890_4,cap_relativeHlawka320Band0BoxCap560890_5,cap_relativeHlawka320Band0BoxCap560890_6,cap_relativeHlawka320Band0BoxCap560890_7,cap_relativeHlawka320Band0BoxCap560890_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560890_0 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3493735491670712429643999922018348447781060717896190410602635445174063651106392371961591857979791427698597771013112185572921720262742277348675337124904678478302369969420844231978837183806967590188908500507644594517292100701378219557299105066963200 (-86515353684044215542003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560890_1 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3498923649697325718900602246781582323182897325535819050240336048461568027394607332198294586904797710402904576530565298311147486728823450987225570966042980033514346634787503165530092440117329388741617656715077048023522923294207368434656343569518849 (-21660956772756870346629/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560890_2 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3498799744444758937004024827147210598308427139642267891356768834094569648718764117836125426902834292069710095006155156574825760109727155192281092349127336540267414990929952658441111700508660295946106471131828655078074990298981710724969684582846722 (-1732815166419275103/430000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560890_3 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3499275126989346441251575825676464250834551265699331274962719443328741853194014083688262439902312079567895321365593251699426361658816995179047807773227835824373229059758158608989357155521886073991573869826362023178688131899194924728321406047408387 (-21663132429602734453371/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560890_4 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3498822691791302816482643222372787927084799486569040801277865646586150891883297376647343008999357437443879367306511857521963663697804214201620297678138225048962605311435983393987271537009700121488253799758793409119734232019808647262150229445927042 (-21660331726391365921629/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560890_5 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3498035319102664644990965932789597839334008009749878011970188168253385899795779841491959561691416303893281029071430039281952110642165578475696377524602433038726771201312512122483402586093719160130663585482010697636172398868340884142632034821787907 (-21655457160165935690871/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560890_6 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3497090128056803699201678975191340661606253520405935722272046785219467762121454568628806017675849491092888304772163193957061120354623683931064456587316469935507257605725070090335121750602311225144368843187430751990091694965120026396847499786899715 (-216496057321158921/53750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560890_7 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3498005078615333745408343982351082382620318169947487982693783504100998101599544681770976167881219097780677521505600553853547077765148133287289301549870124838059729617407141816467611305399467690177726312412749886800885151110189806385701816068526343 (-21655270551943098234129/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560890_8 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3497912117117244589696230160968280095788954928688217885918879648510096338381275181221627984934491057824405443870485345492045422531955828200647853655073491328608756549933323309978507167927260276881916271694319598746347956648700392975555779376763141 (-21654694662874413665871/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560890_9 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3497650293363028152446121303731549014174171659872311121988881509956293341139955163623375882625929700734628398910314024243812016289319798172268624631250095728207613113941106757641915256591634501624625782254003978786805643749971449537186925940887812 (-21653073712108246415871/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560890_10 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3496900584537163145598173307632524046630458199264193631460120298151446796055857465457225681184399745425117766400644701460140050253055290860101275660362051878632056206146749345585730349222084885087469218428356592694087167910295030412929055881068674 (-10824216447886822809129/2687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560890_11 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3497756955547023252281969922041428358222690550788883614152600927900976558724217415778761675573043084292217017505469024614635988840072722140092587290378912640358832385033841267527711779092257225124755683565751533274076148832327358865339243127865474 (-1082686694571938835579/268750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560890_12 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3497881017081178798664161473462911071909366122614821331574720443416218032060923796263600227048815937801665919959165991463079661306821640070232737699892556560774943709472152128130326175107172727197896573166562333942950550457612367947913052816724230 (-10827251254131856697121/2687500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560890 : ChartTree 80 9 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band0BoxCap560890_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band0BoxCap560890_1)
        (.leaf leaf_relativeHlawka320Band0BoxCap560890_2)))
    (.split 2 false
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band0BoxCap560890_3)
        (.leaf leaf_relativeHlawka320Band0BoxCap560890_4))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560890_5)
          (.split 2 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560890_6)
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560890_7)
              (.leaf leaf_relativeHlawka320Band0BoxCap560890_8))))
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560890_9)
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560890_10)
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560890_11)
              (.leaf leaf_relativeHlawka320Band0BoxCap560890_12))))))

private def supportIndex_relativeHlawka320Band0BoxCap560890 {n : ℕ} (start : ℕ) (h : start+n≤80)
    (j : Fin n) : Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560890_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560890.support (supportIndex_relativeHlawka320Band0BoxCap560890 0 (by decide) j)).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560890_through80 : ∀ j : Fin 16, ((model_relativeHlawka320Band0BoxCap560890.support (supportIndex_relativeHlawka320Band0BoxCap560890 64 (by decide) j)).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560890 : ∀ j, ((model_relativeHlawka320Band0BoxCap560890.support j).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560890 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560890_through64 a
    rwa [hEq] at hValid
  by_cases ht80 : j.val<80
  · let a : Fin 16 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560890 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560890_through80 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560890_0_valid : leaf_relativeHlawka320Band0BoxCap560890_0.Valid model_relativeHlawka320Band0BoxCap560890 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560890_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560890_1_valid : leaf_relativeHlawka320Band0BoxCap560890_1.Valid model_relativeHlawka320Band0BoxCap560890 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560890_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560890_2_valid : leaf_relativeHlawka320Band0BoxCap560890_2.Valid model_relativeHlawka320Band0BoxCap560890 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560890_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560890_3_valid : leaf_relativeHlawka320Band0BoxCap560890_3.Valid model_relativeHlawka320Band0BoxCap560890 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560890_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560890_4_valid : leaf_relativeHlawka320Band0BoxCap560890_4.Valid model_relativeHlawka320Band0BoxCap560890 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560890_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560890_5_valid : leaf_relativeHlawka320Band0BoxCap560890_5.Valid model_relativeHlawka320Band0BoxCap560890 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560890_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560890_6_valid : leaf_relativeHlawka320Band0BoxCap560890_6.Valid model_relativeHlawka320Band0BoxCap560890 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560890_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560890_7_valid : leaf_relativeHlawka320Band0BoxCap560890_7.Valid model_relativeHlawka320Band0BoxCap560890 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560890_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560890_8_valid : leaf_relativeHlawka320Band0BoxCap560890_8.Valid model_relativeHlawka320Band0BoxCap560890 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560890_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560890_9_valid : leaf_relativeHlawka320Band0BoxCap560890_9.Valid model_relativeHlawka320Band0BoxCap560890 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560890_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560890_10_valid : leaf_relativeHlawka320Band0BoxCap560890_10.Valid model_relativeHlawka320Band0BoxCap560890 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560890_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560890_11_valid : leaf_relativeHlawka320Band0BoxCap560890_11.Valid model_relativeHlawka320Band0BoxCap560890 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560890_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560890_12_valid : leaf_relativeHlawka320Band0BoxCap560890_12.Valid model_relativeHlawka320Band0BoxCap560890 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560890) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560890_12 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560890 : tree_relativeHlawka320Band0BoxCap560890.Valid model_relativeHlawka320Band0BoxCap560890 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka320Band0BoxCap560890_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560890_1_valid,leaf_relativeHlawka320Band0BoxCap560890_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560890_3_valid,leaf_relativeHlawka320Band0BoxCap560890_4_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560890_5_valid,⟨leaf_relativeHlawka320Band0BoxCap560890_6_valid,⟨leaf_relativeHlawka320Band0BoxCap560890_7_valid,leaf_relativeHlawka320Band0BoxCap560890_8_valid⟩⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560890_9_valid,⟨leaf_relativeHlawka320Band0BoxCap560890_10_valid,⟨leaf_relativeHlawka320Band0BoxCap560890_11_valid,leaf_relativeHlawka320Band0BoxCap560890_12_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560890 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560890.orders model_relativeHlawka320Band0BoxCap560890.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560890,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560890.orders model_relativeHlawka320Band0BoxCap560890.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560890.orders model_relativeHlawka320Band0BoxCap560890.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560890.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560890_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_8_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560890.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560890.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560890,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560890.signs i (model_relativeHlawka320Band0BoxCap560890.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560890 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridRelative13d4n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative13d4n128,support_relativeHlawka320Band0BoxCap560890,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560890 valid_relativeHlawka320Band0BoxCap560890
private def cap_relativeHlawka320Band0BoxCap560891_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32453/50000000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560891_1_valid : cap_relativeHlawka320Band0BoxCap560891_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560891_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560891_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997019732763/10000000000000:ℚ),(541749/100000000:ℚ),(3033/1000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560891_2_valid : cap_relativeHlawka320Band0BoxCap560891_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560891_2) (p:=(129/40:ℚ)) (caps:=![⟨(40884913/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40884913/312500000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560891_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/8:ℚ),(3/16:ℚ)⟩,⟨(9966768469323/10000000000000:ℚ),(1632461/100000000:ℚ),(1632461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560891_9_valid : cap_relativeHlawka320Band0BoxCap560891_9.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560891_9) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(45230261893/10000000000000:ℚ)⟩,⟨(45230261893/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(45230261893/10000000000000:ℚ),(45230261893/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560891_10 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(3/16:ℚ),(1/4:ℚ)⟩,⟨(2483375380207/2500000000000:ℚ),(162877/10000000:ℚ),(3409159/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560891_10_valid : cap_relativeHlawka320Band0BoxCap560891_10.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560891_10) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(45230261893/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(45230261893/10000000000000:ℚ),(45230261893/10000000000000:ℚ)⟩,⟨(45230261893/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560891_11 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2480605505207/2500000000000:ℚ),(3409159/100000000:ℚ),(251513/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560891_11_valid : cap_relativeHlawka320Band0BoxCap560891_11.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560891_11) (p:=(129/40:ℚ)) (caps:=![⟨(45230261893/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(45230261893/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560891 : ChartReplay 128 108 12 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative13d4n128 (by decide) (13/9:ℚ) 542754256714269045220153465089965055055955089567075582699757493164100642099696790711870645921120018360187759803571103013332146779791249285611344964119829869984179171176032177271862253177520150739212891852933061395733708912664142532418080619893248048154254830134358508938597841920424707095711948482390075271205829725810109786732907516466198537390419521855292484088717084160261077510861117517603014760936199257756701604123628853978224760256749652698193676120200375948817855961537108443614145822081446328446705941605806036695709340195332043139985487705312673563301437151449339322093439654544620308527409449629204990250366368269372096321702364571850359282130590052428302434733225219382801906812968581270889056246842813825873785070028276680114767713157120910294938924930770670184767220825209880669640429727375363412284084390813705812224692136795912998599083486845161306058746297254632579811190179019110756300228525868937612186088606727696091190378073605043039762313408617588226842870257042248193962897184513521493781235471426853034313008630830935665768794140648329021352232221623741983814755038710060615446157526311308648527834894244498733143873820207997086390394534217993576195098432307613827041110145682498687217440714258196100649986432760818600551282938613544255572482952607969039309071196558971124001148856996616305968895295241887982403298157921784606882200237873008043959073581034622434715581545461766436714138696038157356139071421182356272589899151610327018979339185083406042520505054335087387145701462116139424916838668107404753193141633542462309861512516765191574857123662833710804311787054629392475371516382130888920296910173628269043791723455921831343129366967289777581336576388695393530594381543145236201080207124331279906785563436552350864575663332913258261602716328263372140235711836618909524637216979474157059323309939130336818553662155883861231300319260776972127191887346114566211316942764864812991285758016795514272071337714435209784412437079547773574618039436915119742507638572449980323079421571271995748922128849023098354377015949557255467075695921387262440185850750452233867671018358926381600399141571757640324721390235187319860653508229834668426597612154338067952321437691937632465279322175286621290820367221495162908404308867633677610099942108035419231346246917879831659324830923129936967521301814260910329389696043016780029383060930912035696602566650301706591330554043412841471607050079246497504052689043108714629590030008171607204250516880545304630101381491341401325765067612960813310456523721181371145770191252785000287681603503070976806243959045664033739128780669015418394913153342060577770746064343307938728393967129956608457715207115511301325005429825136750570366930737467948957380984793400273230077959640747478716359210319496054452743862063224965621455836074780584638683016 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560890_7,cap_relativeHlawka320Band0BoxCap560891_1,cap_relativeHlawka320Band0BoxCap560891_2,cap_relativeHlawka320Band0BoxCap560890_8,cap_relativeHlawka320Band0BoxCap560890_1,cap_relativeHlawka320Band0BoxCap560890_2,cap_relativeHlawka320Band0BoxCap560890_5,cap_relativeHlawka320Band0BoxCap560890_6,cap_relativeHlawka320Band0BoxCap560890_4,cap_relativeHlawka320Band0BoxCap560891_9,cap_relativeHlawka320Band0BoxCap560891_10,cap_relativeHlawka320Band0BoxCap560891_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560891_0 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3498661956177766570611984967297964510894321343939467636174024028997160202789684924683736241489482702424060551824077049971549261853781226559116195265773663132385996901239193811963133011902871615301798345643848527414999637334971060333457687526560000 (-86637345711956300142003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_1 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3499277523307033643425767619125400870073117601180058532525999981984107201115702611292331749238395403085764601969417585831222979575970171284316559434504676108987020611697897467339412211283554223278061105531445096920018544559529947102068019882524803 (-34661035784033139/8600000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_2 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3484442571681238663849462397928160614975858398013359751757993804165706808489425686235503680216212323490878549723976413025868862238596803266973835395335670995263005839025535421250395699786630707476653459222721563573337491595386922767505381151625347 (-43142615502050937257997/10750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_3 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3498600563560507819372106993131315935334286452212043989434663400186892304118468554799645405176266066613692270964975736776617742829343034870632452159726203076192734327478418768484042224002094969167405724814326264232309186064040346086463733769781377 (-3384211962039087/839843750000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_4 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3499277080509199771838165081373376267788339028552616926621172054640740662599506515260403999212122758021753821897095476814513803536559005815218757882705546548626102845531738991564966688144417205447237222536550218359443878885939810652593580169138305 (-86652579373800898861677/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_5 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3484442050742611095104913281757031741570481818811142281566768800643762100618902073063260202411518106227155733910249112984928777660670266822299488507361516194770334048710894214128499098473026396023893628983354282821029715972318557809983566257987713 (-862852191724788363/215000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_6 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3498211057748675120133640361662383285882260977684947072662690777732972667842293143521493783941787990879932396560068152529188150242213926065060239469904650997042987281757384511702187985491385251559144687669066531775808104618117855558901945424638083 (-346504728055787877/86000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_7 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3498210510763115752946930395299319115759485488047733212617247883847182204750673872680830484201745782306152449233955242066840144391323210437244037866714499991464841245697150967799658807404053293051114964057580607581145336635412071749361227952955521 (-173252333440299459/43000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_8 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3490552999454100533528598975981259281009909556141306878613562684661750984998305834844735109810038128328077479206428413982790404740337770740293578745700391543739502891950467380040261143178689754222274128823002537741959514348639442715695860964483201 (-432182717901083871/107500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_9 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3497657899066991000275680956756765901799348741216506293610100550705841943458533361180719184707008876001927645643931450553456494549208361454045511766300712526222748057735676320695202380333671438342759126732020263878984517157485566126551655340040323 (-1082656035341884159329/268750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_10 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3497333614771329516846358087701783799519339639383674844825047795814968482743885382994534415579986359279092380316539226381437240370045904048273474451023695670189156963769480922671869368137220548198315756547118553237070446557005742667175319224356995 (-86604453470984594328519/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_11 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3485678238105832041435506957569209419712223029787140532685938063827679440269446567588681535153467469836759840631639619260072086238837826550283697675524815535212570033337413285190623270545944468564754681485296133718962592808397009347939751917924483 (-86315830563067985892003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_12 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3497657404175294809994551397800507766823773632216037031192082837727497626648793811015556920536699581827535201059420441093916232785936265285605363544194720448357303709001762523695885357316723360060209087620596096242827803511042595958230351727497345 (-86612471298744763138323/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_13 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3497333041738839129613323531113517223390622586760701016014060709794209839989856799807463692681722370565741659008467821783775901327700841885784244415018758120237502067922777301131997206784103113813367352841146056206844539310210023654740190066602113 (-1082555493481496519421/268750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_14 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3485677691120273094282123717767415946573730121353920877321259072482546485288121649222970124376108878655292236525321484599339878077923385876951463021939891325795351446410297426811571437603249901107108987602794423893194694039889688310090781416697985 (-539473862127779297523/134375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_15 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3490210560447268328496495685880493031570462001751410759082536903829885120718137034695231563380228640208114707555121636715091620526326237264419311422830462985480960886524451745909845695622890821323678267217231694787790793778278815639272410124456065 (-1728561275318575149/430000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_16 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3498600563560507819372106993131315935334286452212043989434663400186892304118468554799645405176266066613692270964975736776617742829343034870632452159726203076158092966922814338218327893724688994728358218008318829233567067659157452132584682109091971 (-86635826185409240742003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_17 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3499277054462268993486267808770120473042909676605407414476634721210189126460978400148648543317929674865322107977267512705159360756599734388253811985890142436499606753540033330689377992987365477820577517091800334287214494613066465544714803865190531 (-86652577855531202488323/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_18 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3484775998449813847907708051088755108476521883115336898115998176070802603064021868746367148017384990105052685736630519292579212239290163550147526959601663358835644275506038569569526293326299462423387976836112656421224967417310450537142293117280384 (-86293489505567993892003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_19 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3498221763037471065173130659926708081991741808046494217049649416071552539692684857947136302752258609266383458210298730938386466202390192207587439668192412927949067488376191192002797142243489931994111346011612453058669171778947585829945382388666496 (-216566113973254971/53750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_20 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3498687299841998313514362863087257074052911451430328026295272704196061325158242539659917294278671232260444971583114698488962800869368710831708952860337227342717592352876648040236271591155870671463866231494140250838436690731121665539663631396163849 (-21659493492432140478993/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_21 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3499263640292608362704703444670488495965158750928326961855583931142103343443875765157026564392527979011660353612354465596107511622512695049365736710284105181536666902289699734553132297069633919404989552432639429320788184180237369188354671552811273 (-86652246593405608244289/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_22 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3498982072964407493070745113714644633148741443905383652721900253294338114759563205365496178054795131759170347455211330401600625623760980748707140780923563906620839201748936051350729700661499444531706105284349185065276410940463864528102029442470153 (-346581100456702599/86000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_23 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3494959879774017889516591624952252090930314537995037815346570304408741433462670186032414213148137025469254308579259064201005636674103289749242516381990309740605497799195519074961961862359075847741331697899434940741140220455032849113802756283846786 (-86545672787984031857997/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_24 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3495829170061841847152501723745930755261699633221623147621923187025794696357207751216720031230878103597177649754878105659199378139625642052836842592470430099142361228875511520473306744980793528599305532800097429630430083232556561627105467044454528 (-86567199541978137219513/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_25 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3489476453733298151315262085256320750784257657705576563611276727472139054244992743865031641315848854547061064088236735891087555332349651396780459651069556557868625073490802638521177835866189863479953146497031545345866722301064437708346795108913415 (-86409886216556953588323/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_26 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3498411410744837436600862853239126041483806001377214752228180844533226823281305807017784840637686175269734159909187718347335269117640714146393782083896707055156309339441955744677078101477439780489346988440479121408770502546088368701995661779063047 (-21657785555863894209129/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_27 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3489414852740588696041887409136886346576642630607559313868760409654537307635838279952586208849810559036823040088981697929484928354074276022309082879987929873706078793575978125427300473046768145952499032265208820059056216867226359617085342393618695 (-86408361401839221/21500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_28 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3495036014954437792880016225314529872698046398448457540571679328105982311707724649514121839063317447383016036956720525278766951350427043966790139715107838062957471872102725374718985341883206842879665623369245656985540272099063778259789371097272581 (-86547556670224977192003/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_29 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3497659461882873685809558012828646842457749298536656061016914662223158130377431547888180952399506175764521377922044814304118463469650103137292046339731365283444281966484182782837703555074796572855732603824959000065433752260517647747363193489604736 (-86612521310329746604317/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_30 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3497333041738839129613323531113517223390622586760701016014060709794209839989856799807463692681722370565741659008467821783775901327700841885784244415018758121026807294283942777895995959334536674885302505709968066232745601017459575034159701849972864 (-86604439879274136811677/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_31 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3485784848195963830088835821769160373327506594331418944947172414709646364089975625761765486869859156242899121283773951850899417566599796194593607206930346126228109583123397905186806939435711880330726300032759291860573675412052135810309801514442880 (-67436305457179991169/16796875000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_32 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3498565504390872436652755001071570874666376856218945061240688239576664166415836843358110908054681606695773881275127502064953127475711694950548088192837786823833010454595697276962977223716524244524422518954443618300204907746166506952603973927096583 (-21658739302792305178371/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_33 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3498411306557112543301773092844171463588872234197346333670970759491339725312106350803075436654471684145063573231912638632506898868532741321401186229418347355748430792705271318269261014118654405805739788565814013621763496384239395401453478843044103 (-86631139945540715105487/21500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_34 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3492071249037218587015093184544002768426685635462309420279907748361590864863156018608073105345794563814092217312107859165537641337456676874576248341824912082726096731521068636635689444067338814265611155337807252304499525315824282904981207958999303 (-21618535066827234703371/5375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560891_35 : ReplayLeaf 108 12 := (decodeReplayLeaf 16 3495432787860125326709070575839439751600026122456536401298739443376037102371985885236019616929957781533113053120263359750512081132369674203132009256222548621893394080567975955938738551891023474907434040439098623772913128537154379187958205788770565 (-10819672863684042140871/2687500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560891 : ChartTree 108 12 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 true
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560891_0)
                (.leaf leaf_relativeHlawka320Band0BoxCap560891_1))
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_2))
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560891_3)
                (.leaf leaf_relativeHlawka320Band0BoxCap560891_4))
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_5)))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560891_6)
            (.leaf leaf_relativeHlawka320Band0BoxCap560891_7)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560891_8))
      (.split 2 true
        (.split 0 true
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_9)
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_10))
            (.leaf leaf_relativeHlawka320Band0BoxCap560891_11))
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_12)
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_13))
            (.leaf leaf_relativeHlawka320Band0BoxCap560891_14)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560891_15)))
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 1 true
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560891_16)
                (.leaf leaf_relativeHlawka320Band0BoxCap560891_17))
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_18))
            (.leaf leaf_relativeHlawka320Band0BoxCap560891_19))
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.split 0 true
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560891_20)
                    (.split 2 false
                      (.leaf leaf_relativeHlawka320Band0BoxCap560891_21)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560891_22)))
                  (.leaf leaf_relativeHlawka320Band0BoxCap560891_23))
                (.leaf leaf_relativeHlawka320Band0BoxCap560891_24))
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_25))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_26)
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_27))))
        (.leaf leaf_relativeHlawka320Band0BoxCap560891_28))
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_29)
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_30))
            (.leaf leaf_relativeHlawka320Band0BoxCap560891_31))
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_32)
              (.leaf leaf_relativeHlawka320Band0BoxCap560891_33))
            (.leaf leaf_relativeHlawka320Band0BoxCap560891_34)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560891_35)))

private def supportIndex_relativeHlawka320Band0BoxCap560891 {n : ℕ} (start : ℕ) (h : start+n≤108)
    (j : Fin n) : Fin 108 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560891_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560891.support (supportIndex_relativeHlawka320Band0BoxCap560891 0 (by decide) j)).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560891_through108 : ∀ j : Fin 44, ((model_relativeHlawka320Band0BoxCap560891.support (supportIndex_relativeHlawka320Band0BoxCap560891 64 (by decide) j)).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560891 : ∀ j, ((model_relativeHlawka320Band0BoxCap560891.support j).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560891 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560891_through64 a
    rwa [hEq] at hValid
  by_cases ht108 : j.val<108
  · let a : Fin 44 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560891 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560891_through108 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560891_0_valid : leaf_relativeHlawka320Band0BoxCap560891_0.Valid model_relativeHlawka320Band0BoxCap560891 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560891_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_1_valid : leaf_relativeHlawka320Band0BoxCap560891_1.Valid model_relativeHlawka320Band0BoxCap560891 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560891_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_2_valid : leaf_relativeHlawka320Band0BoxCap560891_2.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560891_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_3_valid : leaf_relativeHlawka320Band0BoxCap560891_3.Valid model_relativeHlawka320Band0BoxCap560891 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560891_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_4_valid : leaf_relativeHlawka320Band0BoxCap560891_4.Valid model_relativeHlawka320Band0BoxCap560891 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560891_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_5_valid : leaf_relativeHlawka320Band0BoxCap560891_5.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560891_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_6_valid : leaf_relativeHlawka320Band0BoxCap560891_6.Valid model_relativeHlawka320Band0BoxCap560891 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560891_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_7_valid : leaf_relativeHlawka320Band0BoxCap560891_7.Valid model_relativeHlawka320Band0BoxCap560891 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560891_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_8_valid : leaf_relativeHlawka320Band0BoxCap560891_8.Valid model_relativeHlawka320Band0BoxCap560891 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560891_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_9_valid : leaf_relativeHlawka320Band0BoxCap560891_9.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560891_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_10_valid : leaf_relativeHlawka320Band0BoxCap560891_10.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560891_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_11_valid : leaf_relativeHlawka320Band0BoxCap560891_11.Valid model_relativeHlawka320Band0BoxCap560891 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560891_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_12_valid : leaf_relativeHlawka320Band0BoxCap560891_12.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560891_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_13_valid : leaf_relativeHlawka320Band0BoxCap560891_13.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560891_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_14_valid : leaf_relativeHlawka320Band0BoxCap560891_14.Valid model_relativeHlawka320Band0BoxCap560891 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560891_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_15_valid : leaf_relativeHlawka320Band0BoxCap560891_15.Valid model_relativeHlawka320Band0BoxCap560891 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560891_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_16_valid : leaf_relativeHlawka320Band0BoxCap560891_16.Valid model_relativeHlawka320Band0BoxCap560891 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560891_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_17_valid : leaf_relativeHlawka320Band0BoxCap560891_17.Valid model_relativeHlawka320Band0BoxCap560891 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560891_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_18_valid : leaf_relativeHlawka320Band0BoxCap560891_18.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560891_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_19_valid : leaf_relativeHlawka320Band0BoxCap560891_19.Valid model_relativeHlawka320Band0BoxCap560891 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560891_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_20_valid : leaf_relativeHlawka320Band0BoxCap560891_20.Valid model_relativeHlawka320Band0BoxCap560891 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560891_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_21_valid : leaf_relativeHlawka320Band0BoxCap560891_21.Valid model_relativeHlawka320Band0BoxCap560891 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560891_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_22_valid : leaf_relativeHlawka320Band0BoxCap560891_22.Valid model_relativeHlawka320Band0BoxCap560891 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560891_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_23_valid : leaf_relativeHlawka320Band0BoxCap560891_23.Valid model_relativeHlawka320Band0BoxCap560891 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560891_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_24_valid : leaf_relativeHlawka320Band0BoxCap560891_24.Valid model_relativeHlawka320Band0BoxCap560891 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560891_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_25_valid : leaf_relativeHlawka320Band0BoxCap560891_25.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560891_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_26_valid : leaf_relativeHlawka320Band0BoxCap560891_26.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560891_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_27_valid : leaf_relativeHlawka320Band0BoxCap560891_27.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560891_27 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_28_valid : leaf_relativeHlawka320Band0BoxCap560891_28.Valid model_relativeHlawka320Band0BoxCap560891 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560891_28 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_29_valid : leaf_relativeHlawka320Band0BoxCap560891_29.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560891_29 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_30_valid : leaf_relativeHlawka320Band0BoxCap560891_30.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560891_30 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_31_valid : leaf_relativeHlawka320Band0BoxCap560891_31.Valid model_relativeHlawka320Band0BoxCap560891 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560891_31 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_32_valid : leaf_relativeHlawka320Band0BoxCap560891_32.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560891_32 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_33_valid : leaf_relativeHlawka320Band0BoxCap560891_33.Valid model_relativeHlawka320Band0BoxCap560891 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560891_33 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_34_valid : leaf_relativeHlawka320Band0BoxCap560891_34.Valid model_relativeHlawka320Band0BoxCap560891 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560891_34 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560891_35_valid : leaf_relativeHlawka320Band0BoxCap560891_35.Valid model_relativeHlawka320Band0BoxCap560891 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560891) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560891_35 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560891 : tree_relativeHlawka320Band0BoxCap560891.Valid model_relativeHlawka320Band0BoxCap560891 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560891_0_valid,leaf_relativeHlawka320Band0BoxCap560891_1_valid⟩,leaf_relativeHlawka320Band0BoxCap560891_2_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560891_3_valid,leaf_relativeHlawka320Band0BoxCap560891_4_valid⟩,leaf_relativeHlawka320Band0BoxCap560891_5_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560891_6_valid,leaf_relativeHlawka320Band0BoxCap560891_7_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560891_8_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560891_9_valid,leaf_relativeHlawka320Band0BoxCap560891_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560891_11_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560891_12_valid,leaf_relativeHlawka320Band0BoxCap560891_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560891_14_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560891_15_valid⟩⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560891_16_valid,leaf_relativeHlawka320Band0BoxCap560891_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560891_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560891_19_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560891_20_valid,⟨leaf_relativeHlawka320Band0BoxCap560891_21_valid,leaf_relativeHlawka320Band0BoxCap560891_22_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560891_23_valid⟩,leaf_relativeHlawka320Band0BoxCap560891_24_valid⟩,leaf_relativeHlawka320Band0BoxCap560891_25_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560891_26_valid,leaf_relativeHlawka320Band0BoxCap560891_27_valid⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560891_28_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560891_29_valid,leaf_relativeHlawka320Band0BoxCap560891_30_valid⟩,leaf_relativeHlawka320Band0BoxCap560891_31_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560891_32_valid,leaf_relativeHlawka320Band0BoxCap560891_33_valid⟩,leaf_relativeHlawka320Band0BoxCap560891_34_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560891_35_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560891 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560891.orders model_relativeHlawka320Band0BoxCap560891.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560891,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560891.orders model_relativeHlawka320Band0BoxCap560891.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560891.orders model_relativeHlawka320Band0BoxCap560891.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560891.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560890_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560891_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560891_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560890_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560891_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560891_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560891_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560891.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560891.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560891,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560891.signs i (model_relativeHlawka320Band0BoxCap560891.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560891 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridRelative13d4n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative13d4n128,support_relativeHlawka320Band0BoxCap560891,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560891 valid_relativeHlawka320Band0BoxCap560891
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(13/4 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560890 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560891 p ha hb X h he ht

#print axioms solution
