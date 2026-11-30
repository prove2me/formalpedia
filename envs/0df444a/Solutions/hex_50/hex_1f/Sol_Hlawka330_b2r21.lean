-- Prove2me | solution 1 for Hlawka330.b2r21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:30:14.707335+00:00
-- url     : https://prove2.me/submissions/fb879f41-0755-4508-8b59-b9592ab05c23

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

def gridExponentsRelative2187d640n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221603008622, 10221603008625), (10444620991029, 10444620991032), (10669041337167, 10669041337170),
  (10894851736501, 10894851736504), (11122040166584, 11122040166587), (11350594882224, 11350594882227), (11580504405209, 11580504405212),
  (11811757514553, 11811757514556), (12044343237225, 12044343237228), (12278250839343, 12278250839346), (12513469817785, 12513469817788),
  (12749989892214, 12749989892217), (12987800997473, 12987800997476), (13226893276335, 13226893276338), (13467257072594, 13467257072597),
  (13708882924460, 13708882924463), (13951761558262, 13951761558265), (14195883882423, 14195883882426), (14441240981701, 14441240981704),
  (14687824111682, 14687824111685), (14935624693506, 14935624693509), (15184634308814, 15184634308817), (15434844694915, 15434844694918),
  (15686247740141, 15686247740144), (15938835479402, 15938835479405), (16192600089914, 16192600089917), (16447533887099, 16447533887102),
  (16703629320650, 16703629320653), (16960878970747, 16960878970750), (17219275544418, 17219275544421), (17478811872043, 17478811872046),
  (17739480903988, 17739480903991), (18001275707364, 18001275707367), (18264189462907, 18264189462910), (18528215461978, 18528215461981),
  (18793347103657, 18793347103660), (19059577891961, 19059577891964), (19326901433146, 19326901433149), (19595311433109, 19595311433112),
  (19864801694883, 19864801694886), (20135366116214, 20135366116217), (20406998687226, 20406998687229), (20679693488162, 20679693488165),
  (20953444687198, 20953444687201), (21228246538338, 21228246538341), (21504093379369, 21504093379372), (21780979629893, 21780979629896),
  (22058899789409, 22058899789412), (22337848435472, 22337848435475), (22617820221900, 22617820221903), (22898809877040, 22898809877043),
  (23180812202088, 23180812202091), (23463822069467, 23463822069470), (23747834421242, 23747834421245), (24032844267597, 24032844267600),
  (24318846685349, 24318846685352), (24605836816511, 24605836816514), (24893809866893, 24893809866896), (25182761104750, 25182761104753),
  (25472685859468, 25472685859471), (25763579520280, 25763579520283), (26055437535036, 26055437535039), (26348255408987, 26348255408990),
  (26642028703623, 26642028703626)
]

def supportGridRelative2187d640n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative2187d640n64[i.val]!⟩

theorem supportGridValidRelative2187d640n64 : supportGridRelative2187d640n64.Valid (2187/1547:ℚ) (2187/1547:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (273/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2252195505927/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1545792156999/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12252195505927/10000000000000 : ℝ) ^ (273/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12252195505927/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(273/80:ℚ)) ⟨12252195505927, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6898993831463/5000000000000 : ℝ) ^ (273/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6898993831463/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(273/80:ℚ)) ⟨6898993831463, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (273/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2741339/2210000:ℚ),(3314729133/1547000000:ℚ),(361943/500000:ℚ),(2252195505927/10000000000000:ℚ),(1545792156999/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0210_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(194131/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0210_0_valid : cap_relativeHlawka330Band2Box0210_0.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0210_0) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0210_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(36473/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0210_1_valid : cap_relativeHlawka330Band2Box0210_1.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0210_1) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(777930071/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(777930071/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0210_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998029279107/10000000000000:ℚ),(351789/100000000:ℚ),(194121/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0210_2_valid : cap_relativeHlawka330Band2Box0210_2.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0210_2) (p:=(273/80:ℚ)) (caps:=![⟨(777930071/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(777930071/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0210_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(97009/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0210_3_valid : cap_relativeHlawka330Band2Box0210_3.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0210_3) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0210_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(97009/50000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0210_4_valid : cap_relativeHlawka330Band2Box0210_4.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0210_4) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0210_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(1030643/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0210_5_valid : cap_relativeHlawka330Band2Box0210_5.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0210_5) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0210_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(1030043/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0210_6_valid : cap_relativeHlawka330Band2Box0210_6.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0210_6) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0210_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000000351/5000000000000:ℚ),(1030643/100000000:ℚ),(1030643/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0210_7_valid : cap_relativeHlawka330Band2Box0210_7.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0210_7) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0210_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(1030043/100000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0210_8_valid : cap_relativeHlawka330Band2Box0210_8.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0210_8) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0210 : ChartReplay 64 105 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2187d640n64 (by decide) (2187/1547:ℚ) 553265562179554031687978188727909464889860311128773730869605888494479019392076351535375908719970006365256493396856440221516277569535441408307163108746188398021787754689114161487336511905549354644731468469100764010071520947226554729566460342863653277101549507915730029063442358775854152615121943115495215993606997252639165333479053828399379049890163958335605155149623985515301275701007875674469025845316296990241857511040201663247404383947865818558861488452807553187284662782789409561120594095911965738895265101274445303239001597539509484240075466379679283557285385946865827265820289299551278983875375613693824610763999213283669514881421463499580844772295433396025147931306620549073418868454638629455282205501940165642862052050066907945945780446429484109575754238608425558708006478695061824803447540404090601187488175328969151978659315756810322020873643379415281629051167552412880164368250732384421092858444081655945183979293910248488735450153097388420165106964694847836881565409694188521129603542766104330879103256676147581293410549169903660650349145215352285255682738046601999392699566436876558101824400060007600401739919316160807058243611354262121803608861441137280511018958566917499245750471290788647289323165512372744858334140055178418713686561422672685427319480462383174289167417738574190933668989747933102620393810745358912898404737897110651165710658851874857962662286004487493373722390540517680878245008263450922402279935490229121338462960173593921166856510966863395623633083840664845305557435340654812317157569616050122878737579707152725311854192080550201569525645256658277728114870615642590089748592489754415494568203833526273028691136200556155323432200725098353894991662990102369118125072287176930425850083209788895128866576164714410259829422233753941308651005303684399860550244795445665330833995517165291368101081015167297535142852972174260061825295684075209764480724508021712159451426213698328564813976104179432828235418993178072622851320865326175811012398794719332358578343969537157996533970876540375693608970793409040584795947702741580557367181387418922652460475254327061948996420453813639128660579346293942214417499738245259023380012913519180602461459848826452815665487256373685125931520304881329363810164806550116439937181057147388330250757728419568291767819732399821186244322243423778014849635194321084006141692282305201902643772411974952731806031022134816032718913211667496852926013486639720891120015356513916782810879502869653415714463731473512260859829734416473471622730258623674715897771358743915241621398328991983928045653231780696597631300365866178734074058006734570790657371623068061562301956543564775129274849479843474975088311670987706812640178379829325473407789262757300387345674917062926937 j.val
  caps := ![cap_relativeHlawka330Band2Box0210_0,cap_relativeHlawka330Band2Box0210_1,cap_relativeHlawka330Band2Box0210_2,cap_relativeHlawka330Band2Box0210_3,cap_relativeHlawka330Band2Box0210_4,cap_relativeHlawka330Band2Box0210_5,cap_relativeHlawka330Band2Box0210_6,cap_relativeHlawka330Band2Box0210_7,cap_relativeHlawka330Band2Box0210_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0210_0 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3856038669780159671839455616196508660842776371131925099404768932320688568981981601778837894771642437638118681341277824076103497745817439565430760638873057549588347589946910299942541575222337822637196915764954517464204308350818115033979567201030400 (-245379547838000557690149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_1 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3855977876242322815385382729412309843158642664863470838223843517143990510087265934355154340477172434248936692310887551693947498171713924520411674379439351202372947598308000780433301724507889135066661812363600411971302588305827951454117982205088000 (-245375683633295888290149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_2 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3856067894437166142511505939485371201582708889301358744499033831161276188969779967950029545984925333397895826145311036536788046697596676391188309335399438041458567801137494258195883213184684685276949644687012695217102460166979196093746557096075393 (-19630512851246857077/4420000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_3 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3857123732847522815841908019164136791901289107579372460941401408299528780070768288482147930948911140346181778132108522732347786265576315120738416592434858844394614939874726339737851223867782293280062383792756346420478711436802059184519909211083010 (-490897202974909425704553/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_4 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3856952864977679997580088586320648154615447279303591870568889325569128262632430330053377648752019222049840511904074329565337174274734500781947234594257219154461894418112787768441969669366246737621360167137085315398683409843933959823438333925626112 (-490875449687561954140149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_5 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3856911424309856866676447675889042678404580103226019943709894438626039434466316723570360145009853947077588292289897143945641988800858124459018409855238804698520527548237270946497126975002088793365795726411971909146362507471413056480379775547838720 (-490870171692967181070447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_6 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3856767515013991030920952259920726057655075382742055653968492024341456465123923003540044009551646337675168938845053265391097690834398235416070399265654107566209267099465973104042618750022934030268184577652122171144298976171297339204273948073103616 (-490851859328596375540149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_7 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3857143398280713073926605051148303604897349883765939929581759694115656176024381248581642136950946923743038967666275087022394673636512458228191385248190201994269732552595566567527111805965589393153807524059464422774078296022791198935651259711975554 (-490899701321642801520447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_8 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3856941195952422599020477545416147998031771802806762196639039802595882018099376568402464127108235348389659514498876136835603077372740324992553564889280923874091880081338559525877604123039364100113567966592416761673092376423104964476318315880153216 (-490873976455123249320447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_9 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3856576643100849794924364189309717326937063954304159966511679947225250590665781432302665226477253305549818621330257833825752245117504782455634193074088682294561368512237249012239167981549974994701906153384889760313920733146829060453415695204495488 (-490827559965999909270447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_10 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3856377931061363714615670743320107185589686945020561243332651373116490257319833758021325607891915027095063471761246240156635344949462621624590357700477926501973006471696991882358649886645627409539955390475924286283035020837165884631964612797780096 (-490802270150001397920447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_11 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3856336672722060686724433202865558534259759754207518277450877744294224828117808541523025495821544253495689909876462077021356937393794616695798171026862583098072975473416197423375649628568626798274079664649288038547232591875280255602465078195482752 (-490797021153309418620447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_12 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3856753970609674774726912960588983619136248033464393669319379303938798295044534349207419649967049991352624306638499518080044725117921293363186167733518699774591157366365818792777338560177406143049764083488413681745984397914044532898560139202629895 (-122712534048481693466403/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0210_13 : ReplayLeaf 105 9 := (decodeReplayLeaf 16 3857127353370984675077273409587360271563811089805755105584575430947625059980443221289270262879332745521787358360128876035337102681508184883541331503544968383869727851837621002422188384613975305927320924701157197905456679388717001707053539755266311 (-490897667345564729975463/110500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0210 : ChartTree 105 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band2Box0210_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band2Box0210_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band2Box0210_2)
                    (.leaf leaf_relativeHlawka330Band2Box0210_3))))
              (.leaf leaf_relativeHlawka330Band2Box0210_4))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band2Box0210_5)
              (.leaf leaf_relativeHlawka330Band2Box0210_6)))
          (.leaf leaf_relativeHlawka330Band2Box0210_7))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0210_8)
            (.leaf leaf_relativeHlawka330Band2Box0210_9))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0210_10)
            (.leaf leaf_relativeHlawka330Band2Box0210_11))))
      (.leaf leaf_relativeHlawka330Band2Box0210_12))
    (.leaf leaf_relativeHlawka330Band2Box0210_13)

private def supportIndex_relativeHlawka330Band2Box0210 {n : ℕ} (start : ℕ) (h : start+n≤105)
    (j : Fin n) : Fin 105 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0210_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0210.support (supportIndex_relativeHlawka330Band2Box0210 0 (by decide) j)).witness).Valid supportGridRelative2187d640n64 (2187/1547:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0210_through105 : ∀ j : Fin 41, ((model_relativeHlawka330Band2Box0210.support (supportIndex_relativeHlawka330Band2Box0210 64 (by decide) j)).witness).Valid supportGridRelative2187d640n64 (2187/1547:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0210 : ∀ j, ((model_relativeHlawka330Band2Box0210.support j).witness).Valid supportGridRelative2187d640n64 (2187/1547:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0210 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0210_through64 a
    rwa [hEq] at hValid
  by_cases ht105 : j.val<105
  · let a : Fin 41 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0210 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0210_through105 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0210_0_valid : leaf_relativeHlawka330Band2Box0210_0.Valid model_relativeHlawka330Band2Box0210 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0210_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_1_valid : leaf_relativeHlawka330Band2Box0210_1.Valid model_relativeHlawka330Band2Box0210 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0210_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_2_valid : leaf_relativeHlawka330Band2Box0210_2.Valid model_relativeHlawka330Band2Box0210 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0210_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_3_valid : leaf_relativeHlawka330Band2Box0210_3.Valid model_relativeHlawka330Band2Box0210 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0210_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_4_valid : leaf_relativeHlawka330Band2Box0210_4.Valid model_relativeHlawka330Band2Box0210 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0210_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_5_valid : leaf_relativeHlawka330Band2Box0210_5.Valid model_relativeHlawka330Band2Box0210 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0210_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_6_valid : leaf_relativeHlawka330Band2Box0210_6.Valid model_relativeHlawka330Band2Box0210 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0210_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_7_valid : leaf_relativeHlawka330Band2Box0210_7.Valid model_relativeHlawka330Band2Box0210 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0210_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_8_valid : leaf_relativeHlawka330Band2Box0210_8.Valid model_relativeHlawka330Band2Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0210_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_9_valid : leaf_relativeHlawka330Band2Box0210_9.Valid model_relativeHlawka330Band2Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0210_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_10_valid : leaf_relativeHlawka330Band2Box0210_10.Valid model_relativeHlawka330Band2Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0210_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_11_valid : leaf_relativeHlawka330Band2Box0210_11.Valid model_relativeHlawka330Band2Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0210_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_12_valid : leaf_relativeHlawka330Band2Box0210_12.Valid model_relativeHlawka330Band2Box0210 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0210_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0210_13_valid : leaf_relativeHlawka330Band2Box0210_13.Valid model_relativeHlawka330Band2Box0210 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0210) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band2Box0210_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0210 : tree_relativeHlawka330Band2Box0210.Valid model_relativeHlawka330Band2Box0210 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0210_0_valid,⟨leaf_relativeHlawka330Band2Box0210_1_valid,⟨leaf_relativeHlawka330Band2Box0210_2_valid,leaf_relativeHlawka330Band2Box0210_3_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0210_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0210_5_valid,leaf_relativeHlawka330Band2Box0210_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0210_7_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0210_8_valid,leaf_relativeHlawka330Band2Box0210_9_valid⟩,⟨leaf_relativeHlawka330Band2Box0210_10_valid,leaf_relativeHlawka330Band2Box0210_11_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0210_12_valid⟩,leaf_relativeHlawka330Band2Box0210_13_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0210 (p : ℝ) (hpa : (273/80 : ℝ)≤p) (hpb : p≤(2187/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0210.orders model_relativeHlawka330Band2Box0210.signs := by
    simpa only [model_relativeHlawka330Band2Box0210,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0210.orders model_relativeHlawka330Band2Box0210.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0210.orders model_relativeHlawka330Band2Box0210.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0210.caps j).Valid (273/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0210_0_valid
    · exact cap_relativeHlawka330Band2Box0210_1_valid
    · exact cap_relativeHlawka330Band2Box0210_2_valid
    · exact cap_relativeHlawka330Band2Box0210_3_valid
    · exact cap_relativeHlawka330Band2Box0210_4_valid
    · exact cap_relativeHlawka330Band2Box0210_5_valid
    · exact cap_relativeHlawka330Band2Box0210_6_valid
    · exact cap_relativeHlawka330Band2Box0210_7_valid
    · exact cap_relativeHlawka330Band2Box0210_8_valid
  have hExtra : model_relativeHlawka330Band2Box0210.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0210.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0210,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0210.signs i (model_relativeHlawka330Band2Box0210.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0210 p (273/80 : ℝ) (2187/640:ℚ) (2187/1547:ℚ) supportGridRelative2187d640n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2187d640n64,support_relativeHlawka330Band2Box0210,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0210 valid_relativeHlawka330Band2Box0210
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (273/80 : ℝ)≤p) (hb : p≤(2187/640 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0210 p ha hb X h he ht

#print axioms solution
