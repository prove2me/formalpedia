-- Prove2me | solution 1 for Hlawka330.b3r44
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:47:41.59413+00:00
-- url     : https://prove2.me/submissions/493b1bc3-a5fe-449c-b592-bb86728287cc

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

def gridExponentsRelative1113d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219990935156, 10219990935159), (10441351902351, 10441351902354), (10664070481151, 10664070481154),
  (10888134548007, 10888134548010), (11113532264881, 11113532264884), (11340252068467, 11340252068470), (11568282659972, 11568282659975),
  (11797612995409, 11797612995412), (12028232276390, 12028232276393), (12260129941355, 12260129941358), (12493295657246, 12493295657249),
  (12727719311571, 12727719311574), (12963391004845, 12963391004848), (13200301043393, 13200301043396), (13438439932477, 13438439932480),
  (13677798369740, 13677798369743), (13918367238947, 13918367238950), (14160137604002, 14160137604005), (14403100703231, 14403100703234),
  (14647247943909, 14647247943912), (14892570897027, 14892570897030), (15139061292278, 15139061292281), (15386711013253, 15386711013256),
  (15635512092839, 15635512092842), (15885456708801, 15885456708804), (16136537179546, 16136537179549), (16388745960056, 16388745960059),
  (16642075637983, 16642075637986), (16896518929896, 16896518929899), (17152068677674, 17152068677677), (17408717845034, 17408717845037),
  (17666459514197, 17666459514200), (17925286882676, 17925286882679), (18185193260180, 18185193260183), (18446172065639, 18446172065642),
  (18708216824329, 18708216824332), (18971321165110, 18971321165113), (19235478817753, 19235478817756), (19500683610369, 19500683610372),
  (19766929466924, 19766929466927), (20034210404840, 20034210404843), (20302520532682, 20302520532685), (20571854047918, 20571854047921),
  (20842205234759, 20842205234762), (21113568462071, 21113568462074), (21385938181352, 21385938181355), (21659308924778, 21659308924781),
  (21933675303314, 21933675303317), (22209032004883, 22209032004886), (22485373792596, 22485373792599), (22762695503032, 22762695503035),
  (23040992044582, 23040992044585), (23320258395835, 23320258395838), (23600489604017, 23600489604020), (23881680783482, 23881680783485),
  (24163827114240, 24163827114243), (24446923840536, 24446923840539), (24730966269471, 24730966269474), (25015949769660, 25015949769663),
  (25301869769929, 25301869769932), (25588721758059, 25588721758062), (25876501279550, 25876501279553), (26165203936439, 26165203936442),
  (26454825386136, 26454825386139)
]

def supportGridRelative1113d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1113d320n64[i.val]!⟩

theorem supportGridValidRelative1113d320n64 : supportGridRelative1113d320n64.Valid (1113/793:ℚ) (1113/793:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (139/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (55187924391/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (377701950863/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (305187924391/250000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(305187924391/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(139/40:ℚ)) ⟨305187924391, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3429581194773/2500000000000 : ℝ) ^ (139/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3429581194773/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(139/40:ℚ)) ⟨3429581194773, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (139/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1211800541/959100000:ℚ),(1683034629/799250000:ℚ),(727283/1000000:ℚ),(55187924391/250000000000:ℚ),(377701950863/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0440_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000491/1000000000000:ℚ),(167411/100000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0440_0_valid : cap_relativeHlawka330Band3Box0440_0.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0440_0) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0440_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1000000000491/1000000000000:ℚ),(30119/100000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0440_1_valid : cap_relativeHlawka330Band3Box0440_1.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0440_1) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(40884913/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40884913/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0440_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998283842697/10000000000000:ℚ),(4761/1562500:ℚ),(41851/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0440_2_valid : cap_relativeHlawka330Band3Box0440_2.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0440_2) (p:=(139/40:ℚ)) (caps:=![⟨(40884913/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(40884913/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0440_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(6693/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0440_3_valid : cap_relativeHlawka330Band3Box0440_3.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0440_3) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0440_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(167411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0440_4_valid : cap_relativeHlawka330Band3Box0440_4.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0440_4) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0440_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(463923/50000000:ℚ),(1689237/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0440_5_valid : cap_relativeHlawka330Band3Box0440_5.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0440_5) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(3636907869/5000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0440_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(167411/100000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0440_6_valid : cap_relativeHlawka330Band3Box0440_6.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0440_6) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0440_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247622148257/1250000000000:ℚ),(1689237/100000000:ℚ),(463923/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0440_7_valid : cap_relativeHlawka330Band3Box0440_7.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0440_7) (p:=(139/40:ℚ)) (caps:=![⟨(3636907869/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3636907869/5000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0440_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(625000000691/625000000000:ℚ),(232081/25000000:ℚ),(232081/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0440_8_valid : cap_relativeHlawka330Band3Box0440_8.Valid (139/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0440_8) (p:=(139/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5055004511/625000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5055004511/625000000000:ℚ),(5055004511/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0440 : ChartReplay 64 69 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1113d320n64 (by decide) (1113/793:ℚ) 5973034958719879239036627989783403653408931003264538141171132011775207805549133640115504921043399051001004151392846717507697572974515808639696492259267237796974537366805714777980346477582303422577563239840243770299326798853755714190337749820810194901084105526269762356462395306560792803233912763661195725199012881856963994215971270565042406874581798137017128069749446145072753389053766894601844586197446516426362054715431615363629471222459115309381776196585176261335940568068042545612858266361851358972753680130102934010886293474604273229770892621800628566229988916868373811194614433493021436816418730936056989814425825177420856236191597193117941149133968845007461354393540585803210193507112093202993967540476904103993155838606774182792297098716553218071060536535672220890830719138667810575551657367810606817226638530028165532209169764551841647881769394450855788476581605902563902484895001605420901782097254611863156280813911893847184669478832527407769273229464666445008416033161370002792701387514171697116598568978115828591067884123313881986617724353354822954247929289005722892117770832488735994246222928379375655744620990149545617962016669476041367885060325452380425928347021301762366384331900524120752456713588361376196899725946166175146335760804403230460813231004761207021293139046562597097124217330788897712399487260816813263198449461858997022246917428106443033127899051674756999972441675148845644687733263116037286155055453057328275205750419773419442702445579739950910491447341793431629742008706580823073109628781113055263855594237459998947589159054719299256271978141080025458644546357192957813730119255459177650594776550438627640015389810091279122444386997361419648341306998829842153427979834744334710189661419676167824087202201505121553040088455193661772658613935942037677923297 j.val
  caps := ![cap_relativeHlawka330Band3Box0440_0,cap_relativeHlawka330Band3Box0440_1,cap_relativeHlawka330Band3Box0440_2,cap_relativeHlawka330Band3Box0440_3,cap_relativeHlawka330Band3Box0440_4,cap_relativeHlawka330Band3Box0440_5,cap_relativeHlawka330Band3Box0440_6,cap_relativeHlawka330Band3Box0440_7,cap_relativeHlawka330Band3Box0440_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0440_0 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3976218924644022775426575572338469875835680628559260589005447226540317979560960196019274941656529102270677886550944361169210514872967686436480337386349945141692300970496360095832809148253626459920325346767896073818340716626376477470970364240175360 (-183015402596323444171247/39962500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0440_1 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3977188677946172907888588683680108082086314625010315184273912207440852849924360903352648200742736508167267274927988896575545001264584410948129219245931722685528706027877177558696630563902265073465371431039125884214677155467366371852143794704720128 (-366120068223411469342497/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0440_2 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3973257961578784317382157166003245875931590102856271820531142513739080644266636782758535855661900080274740767833918492759224164854875540500606905755385214058658260633989309644016751402486711425996042595052804507418183775210671568601579586833719552 (-365758226110104853517503/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0440_3 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3977185838830653247935081426525310575281494775755046805705416587934455156867158229406215830702330677041324518967768244166232896375982013441409258156255679263272540195961545448053803890175757722791743796050273645508163547108535305889328673291084032 (-366119809502209772827503/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0440_4 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3976636170437773400762403037377921506733784839404598662850495859584650140872378721125992644783859936890427832299896702015679000445320277233759958568815884498925595071072758879451696442316203487872365251311067876796204525604879816065591799358812288 (-1830346047033684834327839/399625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0440_5 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3975229167298573839512561772602898024490173316110756256788876545628577316825454344504980439136715853354137007689997080504154245295972750597596097883067603774313878311184901352348595501043144460222218215223783162616219941333925405290855770308182144 (-457424614791135717645463/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0440_6 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3976800161917732004060957580935296103059860388815109684023299692176465047305847740855170829100054330252772486755217100778554265840071306968161137211533186499724716928355747992054941161267020490356308160462139690305336642853778644664273985307517188 (-457605381578759054320463/99906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0440_7 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3977245043505675707737352426386599266697402646950776353188407027420911268583019484543989420078278852200515593030803662504586572662286751257560790783050232236882640438642406787596802907949541607279730263322101795136011549598488350236274008289554562 (-366125264422892066362503/79925000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0440_8 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3976415969679900940089148039377912134055176221470511119963952343065236451065200198689654730320702987755208800438709232728076126806513325250168031359862194882832746788997713243204653201066238030373993517341481711033916141009975678027671769158922370 (-36604893592667177511/7992500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0440_9 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3976310844264857227081866337162800188686499998842987989081445550209266436593385409202584338258142429989834528186652951524207258856547605437454937892636082657849073001314693902832264706735387578812870795821646509945505158854624863904870540496126082 (-228774538121015008435081/49953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0440_10 : ReplayLeaf 69 9 := (decodeReplayLeaf 16 3977073550509480958989079936730418238756551066975080649947887836604849015907077183490425356866348912412640183994031427184470586393094658724630424213684872041293708949830291741379768881012777022752899385023190993902867949359053636121750597514404104 (-457636845937471649576713/99906250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0440 : ChartTree 69 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0440_0)
                (.leaf leaf_relativeHlawka330Band3Box0440_1))
              (.leaf leaf_relativeHlawka330Band3Box0440_2))
            (.leaf leaf_relativeHlawka330Band3Box0440_3))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0440_4)
            (.leaf leaf_relativeHlawka330Band3Box0440_5)))
        (.leaf leaf_relativeHlawka330Band3Box0440_6))
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band3Box0440_7)
          (.leaf leaf_relativeHlawka330Band3Box0440_8))
        (.leaf leaf_relativeHlawka330Band3Box0440_9)))
    (.leaf leaf_relativeHlawka330Band3Box0440_10)

private def supportIndex_relativeHlawka330Band3Box0440 {n : ℕ} (start : ℕ) (h : start+n≤69)
    (j : Fin n) : Fin 69 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0440_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0440.support (supportIndex_relativeHlawka330Band3Box0440 0 (by decide) j)).witness).Valid supportGridRelative1113d320n64 (1113/793:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0440_through69 : ∀ j : Fin 5, ((model_relativeHlawka330Band3Box0440.support (supportIndex_relativeHlawka330Band3Box0440 64 (by decide) j)).witness).Valid supportGridRelative1113d320n64 (1113/793:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0440 : ∀ j, ((model_relativeHlawka330Band3Box0440.support j).witness).Valid supportGridRelative1113d320n64 (1113/793:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0440 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0440_through64 a
    rwa [hEq] at hValid
  by_cases ht69 : j.val<69
  · let a : Fin 5 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0440 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0440_through69 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0440_0_valid : leaf_relativeHlawka330Band3Box0440_0.Valid model_relativeHlawka330Band3Box0440 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0440) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0440_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0440_1_valid : leaf_relativeHlawka330Band3Box0440_1.Valid model_relativeHlawka330Band3Box0440 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0440) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0440_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0440_2_valid : leaf_relativeHlawka330Band3Box0440_2.Valid model_relativeHlawka330Band3Box0440 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0440) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0440_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0440_3_valid : leaf_relativeHlawka330Band3Box0440_3.Valid model_relativeHlawka330Band3Box0440 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0440_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0440_4_valid : leaf_relativeHlawka330Band3Box0440_4.Valid model_relativeHlawka330Band3Box0440 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0440_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0440_5_valid : leaf_relativeHlawka330Band3Box0440_5.Valid model_relativeHlawka330Band3Box0440 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0440) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0440_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0440_6_valid : leaf_relativeHlawka330Band3Box0440_6.Valid model_relativeHlawka330Band3Box0440 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0440_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0440_7_valid : leaf_relativeHlawka330Band3Box0440_7.Valid model_relativeHlawka330Band3Box0440 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0440) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0440_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0440_8_valid : leaf_relativeHlawka330Band3Box0440_8.Valid model_relativeHlawka330Band3Box0440 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0440) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0440_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0440_9_valid : leaf_relativeHlawka330Band3Box0440_9.Valid model_relativeHlawka330Band3Box0440 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0440) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0440_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0440_10_valid : leaf_relativeHlawka330Band3Box0440_10.Valid model_relativeHlawka330Band3Box0440 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0440) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band3Box0440_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0440 : tree_relativeHlawka330Band3Box0440.Valid model_relativeHlawka330Band3Box0440 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0440_0_valid,leaf_relativeHlawka330Band3Box0440_1_valid⟩,leaf_relativeHlawka330Band3Box0440_2_valid⟩,leaf_relativeHlawka330Band3Box0440_3_valid⟩,⟨leaf_relativeHlawka330Band3Box0440_4_valid,leaf_relativeHlawka330Band3Box0440_5_valid⟩⟩,leaf_relativeHlawka330Band3Box0440_6_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0440_7_valid,leaf_relativeHlawka330Band3Box0440_8_valid⟩,leaf_relativeHlawka330Band3Box0440_9_valid⟩⟩,leaf_relativeHlawka330Band3Box0440_10_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0440 (p : ℝ) (hpa : (139/40 : ℝ)≤p) (hpb : p≤(1113/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0440.orders model_relativeHlawka330Band3Box0440.signs := by
    simpa only [model_relativeHlawka330Band3Box0440,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0440.orders model_relativeHlawka330Band3Box0440.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0440.orders model_relativeHlawka330Band3Box0440.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0440.caps j).Valid (139/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0440_0_valid
    · exact cap_relativeHlawka330Band3Box0440_1_valid
    · exact cap_relativeHlawka330Band3Box0440_2_valid
    · exact cap_relativeHlawka330Band3Box0440_3_valid
    · exact cap_relativeHlawka330Band3Box0440_4_valid
    · exact cap_relativeHlawka330Band3Box0440_5_valid
    · exact cap_relativeHlawka330Band3Box0440_6_valid
    · exact cap_relativeHlawka330Band3Box0440_7_valid
    · exact cap_relativeHlawka330Band3Box0440_8_valid
  have hExtra : model_relativeHlawka330Band3Box0440.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0440.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0440,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0440.signs i (model_relativeHlawka330Band3Box0440.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0440 p (139/40 : ℝ) (1113/320:ℚ) (1113/793:ℚ) supportGridRelative1113d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1113d320n64,support_relativeHlawka330Band3Box0440,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0440 valid_relativeHlawka330Band3Box0440
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (139/40 : ℝ)≤p) (hb : p≤(1113/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1211800541/959100000 : ℝ) (1683034629/799250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0440 p ha hb X h he ht

#print axioms solution
