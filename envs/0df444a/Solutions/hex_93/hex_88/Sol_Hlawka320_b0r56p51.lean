-- Prove2me | solution 1 for Hlawka320.b0r56p51
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:14:07.597991+00:00
-- url     : https://prove2.me/submissions/cc247141-eb1e-4315-8d3b-8d05bf89d283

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

def gridExponentsRelative1029d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113585550797, 10113585550800), (10227569209190, 10227569209193), (10341949292026, 10341949292029),
  (10456724136087, 10456724136090), (10571892097701, 10571892097704), (10687451552368, 10687451552371), (10803400894398, 10803400894401),
  (10919738536548, 10919738536551), (11036462909682, 11036462909685), (11153572462431, 11153572462434), (11271065660866, 11271065660869),
  (11388940988173, 11388940988176), (11507196944348, 11507196944351), (11625832045887, 11625832045890), (11744844825493, 11744844825496),
  (11864233831782, 11864233831785), (11983997629007, 11983997629010), (12104134796779, 12104134796782), (12224643929797, 12224643929800),
  (12345523637592, 12345523637595), (12466772544263, 12466772544266), (12588389288235, 12588389288238), (12710372522010, 12710372522013),
  (12832720911933, 12832720911936), (12955433137954, 12955433137957), (13078507893410, 13078507893413), (13201943884791, 13201943884794),
  (13325739831536, 13325739831539), (13449894465812, 13449894465815), (13574406532311, 13574406532314), (13699274788047, 13699274788050),
  (13824498002158, 13824498002161), (13950074955713, 13950074955716), (14076004441522, 14076004441525), (14202285263953, 14202285263956),
  (14328916238747, 14328916238750), (14455896192847, 14455896192850), (14583223964219, 14583223964222), (14710898401686, 14710898401689),
  (14838918364761, 14838918364764), (14967282723483, 14967282723486), (15095990358262, 15095990358265), (15225040159719, 15225040159722),
  (15354431028537, 15354431028540), (15484161875309, 15484161875312), (15614231620393, 15614231620396), (15744639193772, 15744639193775),
  (15875383534905, 15875383534908), (16006463592600, 16006463592603), (16137878324872, 16137878324875), (16269626698813, 16269626698816),
  (16401707690463, 16401707690466), (16534120284685, 16534120284688), (16666863475036, 16666863475039), (16799936263649, 16799936263652),
  (16933337661112, 16933337661115), (17067066686351, 17067066686354), (17201122366514, 17201122366517), (17335503736861, 17335503736864),
  (17470209840649, 17470209840652), (17605239729027, 17605239729030), (17740592460929, 17740592460932), (17876267102967, 17876267102970),
  (18012262729331, 18012262729334), (18148578421689, 18148578421692), (18285213269083, 18285213269086), (18422166367838, 18422166367841),
  (18559436821464, 18559436821467), (18697023740563, 18697023740566), (18834926242736, 18834926242739), (18973143452495, 18973143452498),
  (19111674501170, 19111674501173), (19250518526829, 19250518526832), (19389674674186, 19389674674189), (19529142094520, 19529142094523),
  (19668919945593, 19668919945596), (19809007391568, 19809007391571), (19949403602927, 19949403602930), (20090107756398, 20090107756401),
  (20231119034873, 20231119034876), (20372436627336, 20372436627339), (20514059728785, 20514059728788), (20655987540164, 20655987540167),
  (20798219268285, 20798219268288), (20940754125763, 20940754125766), (21083591330942, 21083591330945), (21226730107831, 21226730107834),
  (21370169686031, 21370169686034), (21513909300676, 21513909300679), (21657948192361, 21657948192364), (21802285607085, 21802285607088),
  (21946920796182, 21946920796185), (22091853016262, 22091853016265), (22237081529150, 22237081529153), (22382605601826, 22382605601829),
  (22528424506366, 22528424506369), (22674537519882, 22674537519885), (22820943924468, 22820943924471), (22967643007143, 22967643007146),
  (23114634059795, 23114634059798), (23261916379124, 23261916379127), (23409489266594, 23409489266597), (23557352028376, 23557352028379),
  (23705503975297, 23705503975300), (23853944422789, 23853944422792), (24002672690838, 24002672690841), (24151688103937, 24151688103940),
  (24300989991031, 24300989991034), (24450577685478, 24450577685481), (24600450524991, 24600450524994), (24750607851600, 24750607851603),
  (24901049011602, 24901049011605), (25051773355516, 25051773355519), (25202780238037, 25202780238040), (25354069017996, 25354069017999),
  (25505639058313, 25505639058316), (25657489725955, 25657489725958), (25809620391893, 25809620391896), (25962030431065, 25962030431068),
  (26114719222328, 26114719222331), (26267686148424, 26267686148427), (26420930595936, 26420930595939), (26574451955251, 26574451955254),
  (26728249620521, 26728249620524), (26882322989624, 26882322989627), (27036671464127, 27036671464130), (27191294449250, 27191294449253),
  (27346191353827, 27346191353830)
]

def supportGridRelative1029d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1029d320n128[i.val]!⟩

theorem supportGridValidRelative1029d320n128 : supportGridRelative1029d320n128.Valid (1029/709:ℚ) (1029/709:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2057/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1203407131093/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (834086858007/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6203407131093/5000000000000 : ℝ) ^ (2057/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6203407131093/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2057/640:ℚ)) ⟨6203407131093, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (70374939891/50000000000 : ℝ) ^ (2057/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(70374939891/50000000000:ℚ)) (y:=(3:ℚ)) (p:=(2057/640:ℚ)) ⟨70374939891, 50000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2057/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(120122857/102850000:ℚ),(26865693/11687500:ℚ),(709413/1000000:ℚ),(1203407131093/5000000000000:ℚ),(834086858007/5000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560510_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16783/25000000:ℚ),(311359/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560510_0_valid : cap_relativeHlawka320Band0BoxCap560510_0.Valid (2057/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560510_0) (p:=(2057/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(625723323/500000000000:ℚ)⟩,⟨(269719977/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(269719977/2000000000000:ℚ),(625723323/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560510_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(311359/100000000:ℚ),(311359/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560510_1_valid : cap_relativeHlawka320Band0BoxCap560510_1.Valid (2057/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560510_1) (p:=(2057/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(625723323/500000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(625723323/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560510_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499236792579/2500000000000:ℚ),(111117/20000000:ℚ),(31133/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560510_2_valid : cap_relativeHlawka320Band0BoxCap560510_2.Valid (2057/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560510_2) (p:=(2057/640:ℚ)) (caps:=![⟨(269719977/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(269719977/2000000000000:ℚ),(625723323/500000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(625723323/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560510_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499236792579/2500000000000:ℚ),(111117/20000000:ℚ),(33563/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560510_3_valid : cap_relativeHlawka320Band0BoxCap560510_3.Valid (2057/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560510_3) (p:=(2057/640:ℚ)) (caps:=![⟨(269719977/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(269719977/2000000000000:ℚ),(269719977/2000000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(269719977/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560510_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996947467073/5000000000000:ℚ),(277767/50000000:ℚ),(277767/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560510_4_valid : cap_relativeHlawka320Band0BoxCap560510_4.Valid (2057/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560510_4) (p:=(2057/640:ℚ)) (caps:=![⟨(269719977/2000000000000:ℚ),(269719977/2000000000000:ℚ)⟩,⟨(269719977/2000000000000:ℚ),(625723323/500000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(269719977/2000000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(625723323/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560510_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2492948986329/2500000000000:ℚ),(311091/100000000:ℚ),(2567683/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560510_5_valid : cap_relativeHlawka320Band0BoxCap560510_5.Valid (2057/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560510_5) (p:=(2057/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(625723323/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7258077087/625000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(625723323/500000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(7258077087/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560510_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(311359/100000000:ℚ),(1439521/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560510_6_valid : cap_relativeHlawka320Band0BoxCap560510_6.Valid (2057/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560510_6) (p:=(2057/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7258077087/625000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(7258077087/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560510_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2492948986329/2500000000000:ℚ),(2567683/100000000:ℚ),(311091/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560510_7_valid : cap_relativeHlawka320Band0BoxCap560510_7.Valid (2057/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560510_7) (p:=(2057/640:ℚ)) (caps:=![⟨(625723323/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(625723323/500000000000:ℚ)⟩,⟨(7258077087/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7258077087/625000000000:ℚ),(625723323/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560510_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1439521/100000000:ℚ),(311359/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560510_8_valid : cap_relativeHlawka320Band0BoxCap560510_8.Valid (2057/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560510_8) (p:=(2057/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(625723323/500000000000:ℚ)⟩,⟨(7258077087/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7258077087/625000000000:ℚ),(625723323/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560510_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9971795950987/10000000000000:ℚ),(2567683/100000000:ℚ),(89893/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560510_9_valid : cap_relativeHlawka320Band0BoxCap560510_9.Valid (2057/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560510_9) (p:=(2057/640:ℚ)) (caps:=![⟨(625723323/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(625723323/500000000000:ℚ),(7258077087/625000000000:ℚ)⟩,⟨(7258077087/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7258077087/625000000000:ℚ),(7258077087/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560510_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1439521/100000000:ℚ),(1439521/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560510_10_valid : cap_relativeHlawka320Band0BoxCap560510_10.Valid (2057/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560510_10) (p:=(2057/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7258077087/625000000000:ℚ)⟩,⟨(7258077087/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7258077087/625000000000:ℚ),(7258077087/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560510_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9971795950987/10000000000000:ℚ),(89893/6250000:ℚ),(2567683/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560510_11_valid : cap_relativeHlawka320Band0BoxCap560510_11.Valid (2057/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560510_11) (p:=(2057/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(625723323/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7258077087/625000000000:ℚ)⟩,⟨(7258077087/625000000000:ℚ),(625723323/500000000000:ℚ)⟩,⟨(7258077087/625000000000:ℚ),(7258077087/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560510 : ChartReplay 128 105 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1029d320n128 (by decide) (1029/709:ℚ) 1167124967715125294349650057397433630852618513565785527907279590379254436373086554066887071778004003207560078356055579733106875452448260722218570435231338161915043867802710465260109151433829957676789275390460390822803136017655703734906223292597523488003618673363432699540270346205713876582678862331650812688957013193602160358733551641955804484425656736781549123584040988229845501923324910313895103968836075683903287974794303491986258987780269179497934025359990568731069358740354895838964448766611360111526669369079690940590676509979794696538787105312226080890251462055235021760107623109269359176710017658715750649383008381546168592076021432553473093740437878498768778903884822843596903882233575926496550106370149320688996524225468253707335972658235434466419749754943837384535728392883543796507766884896908645300068761522604177508760248920325797081860163236355445928946466182526862936413103718253845565980150075689229474326105552016695718859284383917958939902953851560026200507390980470046762855911714267220601773261809893301561090672896684989063627225283803857236808992640933653631408880652434075572417663117507464013518875272593088935961244186964809204655305381256690268194447750797675453154557214708380787511550419153806544734238047277225609717077555342657000514770540523684761036257775224503409351871885183210025365978530790506826125984229316776413636421959301420398203837379205963737754301385720691866943492032713959956031288762671534235148022995819559897866701893969085483082342870999002062609754501478316901317928976258067810388473660168691315131714892211914772339572062573630649319069802273513146969578832646288856270776354335764375993804393614664161524411162771448154430089246339471513190779627157499465720870954948329918253380340186779686344605262105138756002985552473279672480796188816457513026513998979089552936179135091446148442891422715441931958909082475966688848421579492112933510969315812681227082507016400812116423848170592940005022092681878647258498803483097629028985855778799805921211317700278280596042272911289777753791452202900205570172219180783502737569359879684939877706020685716999697547598281646548073383072633961089419120474912812857607372473355410627478984654052170636987576460073271451597682496955540879941454329127610930931038092513863687540009672998244689337588498816521366525587281068099565497471525734622627401577395207972605942305069137687859985424965555664262932267285318172186220661906982380742860749878896602276485259484007039086900828519550718490131987866744040687570297969109585060015556932380856192218067948969202308982421256956778415872212417032892400379866417816066755177209564332696768660075901235935130662982256506576838969914380890840926688692300919716055698390295825499220031 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560510_0,cap_relativeHlawka320Band0BoxCap560510_1,cap_relativeHlawka320Band0BoxCap560510_2,cap_relativeHlawka320Band0BoxCap560510_3,cap_relativeHlawka320Band0BoxCap560510_4,cap_relativeHlawka320Band0BoxCap560510_5,cap_relativeHlawka320Band0BoxCap560510_6,cap_relativeHlawka320Band0BoxCap560510_7,cap_relativeHlawka320Band0BoxCap560510_8,cap_relativeHlawka320Band0BoxCap560510_9,cap_relativeHlawka320Band0BoxCap560510_10,cap_relativeHlawka320Band0BoxCap560510_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560510_0 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3479370270405396131952646824110336616301772649304650337939973792677108962008211240559948132108120029357645007782129776924186275732211948107881734391567911537092285981975804515566146102573574356646762151821836372437520054339872258880361704420937857 (-1030409027568063938084481/257125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_1 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3479432965369223885829830557054767820700345648978115472884044547893184696230075349112513469191265836653733274590879737962806589145568741537243923328022607124104903610714061272384601468758532230577275415278742670138879785962090659060326543657050241 (-515213805405558465614751/128562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_2 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3479472712986507546588839834074211142748670445620487502424625403871735071949291245987957499749632134766729992046921321221750276636217193749679359988580328864040991611594037919076232384081528846997528803717055951543664368643673290673292098300993794 (-1030439372591934231329979/257125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_3 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3479158274430906976792179111270453509560006874538439749393914958592435454008926935439151741082711507147904491659808890930224135108169495440489276584095536522830721959493060941187548030621378386577304596469882096537285906296273597173705210574692483 (-515173121590669464303999/128562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_4 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3479468154773516685024005320800361452046270688624695874152307603836420449877063844671614557521206546221389561987330691956523231905458057560938243367008848184897500906225908779070384542166981916830535377343014090447857715996816676577589311401550084 (-2060876104906125088876203/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_5 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3479252981073399250739021457958029032889124279136702454854330912498032317913708832862497756374117275047070955811427836598895312026666127227371073201421118501730708802504597803643681602490636799154001377720614735706394089728622855385053653005734019 (-82429943813301423153/20570000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_6 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3479475083257263278331508032005663258744081216802684699383256912496911819181156892593816840739445648876565737082086616524644077556523833430493823026804238550105986496706631057395018272247567248224505886218565281231322740723524370213917533192773892 (-515220039679104564603999/128562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_7 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3479281476416326707106943348156636210176544884186560951073054095751901361447296772425244057948701330115358156965947436977895167635284197726214380960410358549764899002360814925043826247390477247780877097891606854319209369081735889900073381890089091 (-128797843070591657594187/32140625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_8 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3479561116271606250377612424525055813074570081030275833553232736804201698476999423798591352919659956754976114723157385447210373593620554185163474924043075871674931924638684580899107882612500773371495702819677982039903498657394663163209981229457668 (-206093113579735992950277/51425000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_9 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3472121201027326092392128401254910225042711129330629520602997742410314516093071079650633686150453743193326277851712908982046286962732015197892854499865849133631122286996494831661680256965442969922853222416423570950154288277989758651724822811697409 (-1028262230260027818029979/257125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_10 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3473757339021862845495940972996011721857231270354860966776999189179393281754822827900623563915498645328461429949673901918141418327850220440036167563204580099287761315599477965742931265658447373672273130080711289314491784420171386542464820656230657 (-4114987144119651183376419/1028500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_11 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3478956619088175465588873147955906335139410491846104695274315335935297461758690763652883000832166229829161226291035491671479605951997656229016673253057142871498287292095571676906750282746414271789702804309469855991411670678330757748040898416398464 (-2060573097526476301462977/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_12 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3470415647960665773332056819734782017484381938439037327009037418285984073545000423908702998522409245602907727710016462984964687227326973124101332827247874085588331762249897487327871196814869894611999443662228472725941441727167678717694691321327744 (-128469643264368881125437/32140625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_13 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3477727229974044580070738293836686975844440513610905159999480117067929038347932288415905084423161218223445862379686890131437876512922638758540860748473497298153744581054357733718578739757234297028435015359210393597773499521535531766992634629251336 (-2059844905912330752064209/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_14 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3478835370622608203874470910651509929517247913671485163252745839651390226809170720808052826722736150957583664253002491717405754972431275332724352450520817938880111308224216943549523622384297434472742620590338627912697110430801436048683558910746888 (-2060501274136736355664209/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_15 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3478559794088624635754143257083226993415060668939057005652124823390655163225354043974576376812242302648950755391345811458057005406259104734292761237523840199464209497294354971395039698840978952947721817940517536963423994799663955336573233152462978 (-515084507627185094148057/128562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_16 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3472317412561399943802944562961063098120078612949180476674483444708506154120596437002154521863144029601633678635014492708719112474905899355308547774423632627860001076604740871366432672939019255024457039381372301305491159200846378320041879599718530 (-2056640673676340678436243/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_17 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3474383924003102184263034461175564817636185894788486429818277725746146573247815888910464565350850636705892226307329566631320306715045769824812599245207308332949926703835236985166509156641225298061220377322846352286272651312148575669867104432279682 (-514466163284324424104307/128562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560510_18 : ReplayLeaf 105 12 := (decodeReplayLeaf 16 3476512922033181641645385925357352549606133624671580053508544741204345030158217076277579532246239420716625749720622119477348399883283258628891229664015733705728752189190662794080025861508261816729456968359770721194017456007466504224693973426421890 (-2059125642505044892146981/514250000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560510 : ChartTree 105 12 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.split 2 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560510_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560510_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560510_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560510_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560510_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560510_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560510_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560510_7)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560510_8)))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560510_9))
            (.leaf leaf_relativeHlawka320Band0BoxCap560510_10))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560510_11)
            (.leaf leaf_relativeHlawka320Band0BoxCap560510_12)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560510_13))
      (.leaf leaf_relativeHlawka320Band0BoxCap560510_14))
    (.split 1 false
      (.split 2 false
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560510_15)
          (.leaf leaf_relativeHlawka320Band0BoxCap560510_16))
        (.leaf leaf_relativeHlawka320Band0BoxCap560510_17))
      (.leaf leaf_relativeHlawka320Band0BoxCap560510_18))

private def supportIndex_relativeHlawka320Band0BoxCap560510 {n : ℕ} (start : ℕ) (h : start+n≤105)
    (j : Fin n) : Fin 105 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560510_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560510.support (supportIndex_relativeHlawka320Band0BoxCap560510 0 (by decide) j)).witness).Valid supportGridRelative1029d320n128 (1029/709:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560510_through105 : ∀ j : Fin 41, ((model_relativeHlawka320Band0BoxCap560510.support (supportIndex_relativeHlawka320Band0BoxCap560510 64 (by decide) j)).witness).Valid supportGridRelative1029d320n128 (1029/709:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560510 : ∀ j, ((model_relativeHlawka320Band0BoxCap560510.support j).witness).Valid supportGridRelative1029d320n128 (1029/709:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560510 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560510_through64 a
    rwa [hEq] at hValid
  by_cases ht105 : j.val<105
  · let a : Fin 41 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560510 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560510_through105 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560510_0_valid : leaf_relativeHlawka320Band0BoxCap560510_0.Valid model_relativeHlawka320Band0BoxCap560510 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560510_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_1_valid : leaf_relativeHlawka320Band0BoxCap560510_1.Valid model_relativeHlawka320Band0BoxCap560510 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560510_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_2_valid : leaf_relativeHlawka320Band0BoxCap560510_2.Valid model_relativeHlawka320Band0BoxCap560510 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560510_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_3_valid : leaf_relativeHlawka320Band0BoxCap560510_3.Valid model_relativeHlawka320Band0BoxCap560510 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560510_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_4_valid : leaf_relativeHlawka320Band0BoxCap560510_4.Valid model_relativeHlawka320Band0BoxCap560510 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560510_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_5_valid : leaf_relativeHlawka320Band0BoxCap560510_5.Valid model_relativeHlawka320Band0BoxCap560510 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560510_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_6_valid : leaf_relativeHlawka320Band0BoxCap560510_6.Valid model_relativeHlawka320Band0BoxCap560510 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560510_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_7_valid : leaf_relativeHlawka320Band0BoxCap560510_7.Valid model_relativeHlawka320Band0BoxCap560510 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560510_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_8_valid : leaf_relativeHlawka320Band0BoxCap560510_8.Valid model_relativeHlawka320Band0BoxCap560510 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560510_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_9_valid : leaf_relativeHlawka320Band0BoxCap560510_9.Valid model_relativeHlawka320Band0BoxCap560510 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560510_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_10_valid : leaf_relativeHlawka320Band0BoxCap560510_10.Valid model_relativeHlawka320Band0BoxCap560510 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560510_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_11_valid : leaf_relativeHlawka320Band0BoxCap560510_11.Valid model_relativeHlawka320Band0BoxCap560510 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560510_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_12_valid : leaf_relativeHlawka320Band0BoxCap560510_12.Valid model_relativeHlawka320Band0BoxCap560510 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560510_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_13_valid : leaf_relativeHlawka320Band0BoxCap560510_13.Valid model_relativeHlawka320Band0BoxCap560510 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560510_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_14_valid : leaf_relativeHlawka320Band0BoxCap560510_14.Valid model_relativeHlawka320Band0BoxCap560510 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560510_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_15_valid : leaf_relativeHlawka320Band0BoxCap560510_15.Valid model_relativeHlawka320Band0BoxCap560510 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560510_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_16_valid : leaf_relativeHlawka320Band0BoxCap560510_16.Valid model_relativeHlawka320Band0BoxCap560510 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560510_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_17_valid : leaf_relativeHlawka320Band0BoxCap560510_17.Valid model_relativeHlawka320Band0BoxCap560510 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560510_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560510_18_valid : leaf_relativeHlawka320Band0BoxCap560510_18.Valid model_relativeHlawka320Band0BoxCap560510 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560510) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560510_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560510 : tree_relativeHlawka320Band0BoxCap560510.Valid model_relativeHlawka320Band0BoxCap560510 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560510_0_valid,leaf_relativeHlawka320Band0BoxCap560510_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560510_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560510_3_valid,leaf_relativeHlawka320Band0BoxCap560510_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560510_5_valid,leaf_relativeHlawka320Band0BoxCap560510_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560510_7_valid,leaf_relativeHlawka320Band0BoxCap560510_8_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560510_9_valid⟩,leaf_relativeHlawka320Band0BoxCap560510_10_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560510_11_valid,leaf_relativeHlawka320Band0BoxCap560510_12_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560510_13_valid⟩,leaf_relativeHlawka320Band0BoxCap560510_14_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560510_15_valid,leaf_relativeHlawka320Band0BoxCap560510_16_valid⟩,leaf_relativeHlawka320Band0BoxCap560510_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560510_18_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560510 (p : ℝ) (hpa : (2057/640 : ℝ)≤p) (hpb : p≤(1029/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120122857/102850000 : ℝ) (26865693/11687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560510.orders model_relativeHlawka320Band0BoxCap560510.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560510,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560510.orders model_relativeHlawka320Band0BoxCap560510.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560510.orders model_relativeHlawka320Band0BoxCap560510.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560510.caps j).Valid (2057/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560510_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560510.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560510.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560510,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560510.signs i (model_relativeHlawka320Band0BoxCap560510.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560510 p (2057/640 : ℝ) (1029/320:ℚ) (1029/709:ℚ) supportGridRelative1029d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1029d320n128,support_relativeHlawka320Band0BoxCap560510,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560510 valid_relativeHlawka320Band0BoxCap560510
private def model_relativeHlawka320Band0BoxCap560511 : ChartReplay 128 169 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1029d320n128 (by decide) (1029/709:ℚ) 3843501906762379180720322503801562907759316294977383744373689538076506486454891136631402316108837959587934056013749109776033896142310414983313394901768930830347391269939626732696807296330547349391665864743112718557926908052336252936389527807063453369654034255827335105495041504848058058342005492558818707308900285645801522950139783696753879965500610728956602857124178612548955746797778469376928653415455764632531493694317696197510115231166417273288379996233027645159821030036610542564467267297789295366473926110396195359386525678375836819250954485702794786103205125857642183868592256053219384878128331681243357764746631462698933179424343156594024971911832136254357436382254703408820587466046466675201897031503276874458703229710986302598043269362829926539211790218944063209303813758497215125596298826751334433411971284425668927060862483222919586979995258716179164607939619363084305953047215391127197063441673081494363439652828271171179046698184161308927150738396111664891700704976509952526494460657154910821393836488875854228805120540213841557348468604383809170759216613992350492536050585098678398166166881867704007722934217333316826314224971065043834911984825370127781478820705224137545359403051471229117554042032262625347965957127835707307194497051945687672865851544379559216758050822684976056281353720408714193149169625920285515314624686541437421071172331708805546965379899358744598623621163947383587657451518447510423847947077435467695355399725485070807661722019945005924388782197518753545739347025915372757986913785534716591397686559500820689187805543283450164550370844615832992226840848336781667679346433340318485317695292233652839414388789512010657636306789021183230777813369996183085661857041494311063577373098366346823444250667133413260256495327752613731065825247887783288942970378708234629312399976089748918059230127654476773827954021099609579035770275431916869911454656078059844417232281784982532236719838834269933504848912167269870509852460085138616115301864586557832224323086954848122850019778705757092196032447422939685093886609767938852181416107688567889726374387700091489257307842003999239764641272709139226124404815820269022972191888184674668946058406004498517475393066309419781530522932065321984155874764840923599522165599962915407099126254896749612680249319808192174877525248338918975982830292512941183540550551349520732546451658642298642745895506383516711970047111647449302280957797046780608590898691232204028154146599921668939537031309293606979547627690487271264257465688010240076982055955819662529185734922522489480463573173869381025254443790178425633079488552395757302806644710492905868533148527144739897418677971255238543085544368410569632884299789578721836609987343562109287460973438474103368586529627507378889990142351866406309829563852227809779619463972967126931565248798999507418426095946374512470720496043738410420313498733391021738175404405886470435639925445560471782259075204291518397946034232249766277838366070005313710211491740962898361147021184401156446056429883623691037358687295771535972006483138615037780310938113946500579318898347276252899669238263205914412962186174017095903163099469197911634877555879937159145854180559453275116180412197589951798444324067819351949658893794182306356396021277229450088768203062180278675588209208932555085393859005558245069061235828639324239703546861332723057648138928970685082567805204231517070959376928916230033524070391822070664729787279774324571607050630685706051895993368086255856345878158636361850169059619011746201904984962605114413091767703473211691836495268194746321368736079241574676229266704934421891634528806388978192442367280775107878702760542433151990707508578748553529721512642575759584096178139995457495943250233048360445251591403007826263480922957865488369060913008186358321253939552645587877187971047677588582072771931646954544695645273605855344816013838787350109492796921069566717007953279872510263343979929460635655922619089612811576001387154565709819854917077045688072023211333152404378691356701243385855994578151316515471855023031335262492795841677459177789744140139185240378525140992780336830970770781251113872106593444347140999424114718877661403806356174477835823030094754128396031531612823013825367873456403071651936051202112254177053991784735126301632625663156283095048603710499407927140126096223712284114397374484452283248497289764520879894762262643787291312574003603725661518469 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560510_0,cap_relativeHlawka320Band0BoxCap560510_1,cap_relativeHlawka320Band0BoxCap560510_2,cap_relativeHlawka320Band0BoxCap560510_3,cap_relativeHlawka320Band0BoxCap560510_4,cap_relativeHlawka320Band0BoxCap560510_5,cap_relativeHlawka320Band0BoxCap560510_7,cap_relativeHlawka320Band0BoxCap560510_8,cap_relativeHlawka320Band0BoxCap560510_9,cap_relativeHlawka320Band0BoxCap560510_10,cap_relativeHlawka320Band0BoxCap560510_11,cap_relativeHlawka320Band0BoxCap560510_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560511_0 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479455938762699705590396259168735810299869172719419688865424257042990146599402799256822138091062461276183887919186361843180733157894595594666947882149835414165976843268092808430551263583602862190278160704407900914532068042414878246713305504379009 (-2060868833334204030846981/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_1 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479401526723050385935571039218454989325932273916697883455211571390665150649898059056159791314168680771148348903725398642200145993775720841391419501429939141507383578081722595078042530943213720320700494565629508647475023334994662875745048089440385 (-1030418281590826988946981/257125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_2 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479481438708518962510602910128691078293178098838182700931402094591579311514203654901250347995767085147039350773150922457904741823927183162370296919977332756480833955040790360967908657641384533298000577433274465277219386276737719501162335297167489 (-2060883911639726220862977/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_3 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479537465657914029193800959530402058197561201487293387658757250806908996761947622665471612034272958759618965622130869059449568522310354330233361237154744570670797985678805090402371357862151164308680408879699862566573007704444389000138888802918658 (-1030458551222569025729979/257125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_4 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479309372679833179238411553600010403963266825824351752369792095184877646145274113743788727872199911559040223053828072682098569924990153413501878471797399581759340521358269341471481011108743497102459681619288228431772339883785606916865373179437187 (-2060781979826322223087977/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_5 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479488679755442642024898673831366043658873685874860712907559196180882948304710440092342019463365025426094221406529614579853866990056386925044752444119078431465970764072709244977571945666453561869920073065435718920510142629024438958340800190537988 (-2060888185322558870176203/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_6 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479374906759181428432721808662092568800467105529122056314574695743347284653682773162580190904339069904078808994685043655114856973175626346231108945617546982148029630009079742629567663261206210994263184361088030158459637476712807190550758751187075 (-2060820828286726083337977/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_7 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479553640802300318147607717361713203140635179075624085778703155739249527577504323411625778519447338200289181286984208360249794895860187248051734870642318946429424196557172860344298905700326210391315590683928859185920096781839572372348502822805764 (-2060926701426859218301203/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_8 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479230137914579896972634920855084366115874233928069515420319619537882911791470138662449471996358909839563782422241648065917044537163991124151264388893848865886466991941851498773525526657547552141048269193853498000028246595799367893262827134242947 (-515183759073184393736997/128562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_9 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479384153419821122720821370004329956808810621304015277240553735329131073573576709924338316739598603007591947540487060312754110431655445366279260715585037911635277596693071714489061115906735379841250002037061626916561024735561564833277951538286723 (-515206585413344250997749/128562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_10 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479271734863991312368002969890927579402761087023690309405068973161802001604199328271506261163507466476217053680356608197662509226129468343111153443318512003744478137348801216983277767131776958840514324344651405723167379310093033453318938712830083 (-1030379857716404493731613/257125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_11 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479374177445102591050336212879330855734446746056166702241806646341782628335852665419146780922799016514733072105630372635910703000241616080819090019662322427908963413475557199905086909408374875495411048738380964419970282460941767399198106945249540 (-1030410188830778746594113/257125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_12 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479466383582182417893377013113320044908624555275731512375980277617632246380736033757372979741872947808614713844822454306330787974281947833866448169690895756672477676504794691691115744107841507213688146404457706614823418592757476806650804250796292 (-128804687755432921871403/32140625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_13 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3479402256037128986498781256703465147427960503019792653149005876794048488181442963241693674015428737991177647496471904349909371944058814356653743198141747801301721903959066280466685554356171528307547339137246935296242786847771512346033397314281732 (-515209265465613703949637/128562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_14 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3474596336728493297018289962476716681062956875432289533338340451200626870292945675698363457746270083160596945529937020385200817778354613333563649921501250806851173589303279653368047794544561777605684353176035852921835240961446267833469852901105921 (-2057990464095868748062977/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_15 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3478661689684176954384737023124778751087983372275374671046237448574945885659186383982002598815363025877672479732438700685813847738562976493747060290546121531561669300495656167097558258922305183648997563383124342672917683149996446250971323038097665 (-2060398366429444138087977/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_16 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3474467560699758114172041098502932430896873140095964192473546058343975621618649929789933675302322177559277366404955311566176516767414638595269338463556267015130366899125783460360220165625929751318488165051265024340926110338467110429905484143583489 (-2057914201740114270803973/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_17 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3478894054359004505451351749665255713797201076508735187934715810339949401211582078453133569185665968293671904979150450503395794089935235345481532433116323348335861917864344389279170985275706128001705217531379203333692764286629746788327488871313536 (-1030268031245178597742479/257125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_18 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3477468245335348177475336676286810001832943772910604107284159701139970379797655437461737379788703785437178048978250152907402192395264370948548938395627605762268900182504789420348151004852317432180533112991356268969649085369449121550490116194156672 (-64365359675164598408031/16070312500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_19 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3476058924019255373947964725483193764114119791916379931940884688184464044233843448296172570743201136551981786294956034151396761491683882476659152032766641038843863360095421145404507674593221795905150852078416045226010377624813693259812410001645830 (-257357093813433749666499/64281250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_20 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3478972117012345533901601429787191363584062178506507900910060541081531164196103040339207268984136329038181610330277425319329061916954186156633253708816972595083776087497807225750206681908568881797481264134731702919539520033018287829168421674082561 (-2060582244277096441404753/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_21 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3478651687662528158107725992276765271280508874081249496475667909822140472772744124084603431674445378929272036465869736931227605970231101432853254590437531899013948603658616563095075092986721240151584728434063430177771908799964386808464275116843270 (-515098110310535032041807/128562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_22 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3477593817591523917337837809008100509171107475154827544588137140285115884462117347396552321475283810706197088730556953911190276352812504287609100908753796010608775566620870661335731157771836734727652895601436835933101065589108615673931490672435463 (-514941472395940393641807/128562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_23 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3478907468528664058316100618104730538658418867252073078484548811025502143279373310577166447035734222338754269194241231403281774925935716619953693978893581012443692314234952198690505489607344214866531545838970332383066576784432299634639679974666370 (-1030271958203350373834481/257125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_24 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3477566911111410465154098698117740593680542180896700463226482923583333344270426397491795508344667627449639984202374300487839675104320501929575661333444327610528449816420304034648175670799592736541021935777617997140700668309444314786402544504443010 (-514937479592465228535249/128562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_25 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3476450253116285291598209653331723753572268956394268621405784135152679921925221458035018759675782167842005286352185596966927908102514521346414976150901576866233000376801816782935865519595545248316670279642838643478645230758143073020432105852059778 (-2059088570668145868695247/514250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560511_26 : ReplayLeaf 169 12 := (decodeReplayLeaf 16 3474915541872536612509645437889266106753671906183578131111478392754772466739771977416437529277302421564879860565963384319488030417642056325093413313623667065963429722003405896579446974138570827955563897754141013509028942954460082738243410524283010 (-2058179536908987776421981/514250000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560511 : ChartTree 169 12 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560511_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560511_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560511_2)))
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560511_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560511_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560511_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560511_6)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560511_7))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560511_8)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560511_9)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560511_10)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560511_11)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560511_12)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560511_13)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560511_14))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560511_15)
              (.leaf leaf_relativeHlawka320Band0BoxCap560511_16)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560511_17)
              (.leaf leaf_relativeHlawka320Band0BoxCap560511_18))
            (.leaf leaf_relativeHlawka320Band0BoxCap560511_19)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560511_20)
          (.leaf leaf_relativeHlawka320Band0BoxCap560511_21)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560511_22))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560511_23)
          (.leaf leaf_relativeHlawka320Band0BoxCap560511_24))
        (.leaf leaf_relativeHlawka320Band0BoxCap560511_25))
      (.leaf leaf_relativeHlawka320Band0BoxCap560511_26))

private def supportIndex_relativeHlawka320Band0BoxCap560511 {n : ℕ} (start : ℕ) (h : start+n≤169)
    (j : Fin n) : Fin 169 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560511_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560511.support (supportIndex_relativeHlawka320Band0BoxCap560511 0 (by decide) j)).witness).Valid supportGridRelative1029d320n128 (1029/709:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560511_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560511.support (supportIndex_relativeHlawka320Band0BoxCap560511 64 (by decide) j)).witness).Valid supportGridRelative1029d320n128 (1029/709:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560511_through169 : ∀ j : Fin 41, ((model_relativeHlawka320Band0BoxCap560511.support (supportIndex_relativeHlawka320Band0BoxCap560511 128 (by decide) j)).witness).Valid supportGridRelative1029d320n128 (1029/709:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560511 : ∀ j, ((model_relativeHlawka320Band0BoxCap560511.support j).witness).Valid supportGridRelative1029d320n128 (1029/709:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560511 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560511_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560511 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560511_through128 a
    rwa [hEq] at hValid
  by_cases ht169 : j.val<169
  · let a : Fin 41 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560511 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560511_through169 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560511_0_valid : leaf_relativeHlawka320Band0BoxCap560511_0.Valid model_relativeHlawka320Band0BoxCap560511 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560511_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_1_valid : leaf_relativeHlawka320Band0BoxCap560511_1.Valid model_relativeHlawka320Band0BoxCap560511 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560511_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_2_valid : leaf_relativeHlawka320Band0BoxCap560511_2.Valid model_relativeHlawka320Band0BoxCap560511 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560511_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_3_valid : leaf_relativeHlawka320Band0BoxCap560511_3.Valid model_relativeHlawka320Band0BoxCap560511 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560511_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_4_valid : leaf_relativeHlawka320Band0BoxCap560511_4.Valid model_relativeHlawka320Band0BoxCap560511 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560511_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_5_valid : leaf_relativeHlawka320Band0BoxCap560511_5.Valid model_relativeHlawka320Band0BoxCap560511 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560511_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_6_valid : leaf_relativeHlawka320Band0BoxCap560511_6.Valid model_relativeHlawka320Band0BoxCap560511 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560511_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_7_valid : leaf_relativeHlawka320Band0BoxCap560511_7.Valid model_relativeHlawka320Band0BoxCap560511 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560511_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_8_valid : leaf_relativeHlawka320Band0BoxCap560511_8.Valid model_relativeHlawka320Band0BoxCap560511 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560511_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_9_valid : leaf_relativeHlawka320Band0BoxCap560511_9.Valid model_relativeHlawka320Band0BoxCap560511 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560511_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_10_valid : leaf_relativeHlawka320Band0BoxCap560511_10.Valid model_relativeHlawka320Band0BoxCap560511 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560511_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_11_valid : leaf_relativeHlawka320Band0BoxCap560511_11.Valid model_relativeHlawka320Band0BoxCap560511 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560511_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_12_valid : leaf_relativeHlawka320Band0BoxCap560511_12.Valid model_relativeHlawka320Band0BoxCap560511 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560511_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_13_valid : leaf_relativeHlawka320Band0BoxCap560511_13.Valid model_relativeHlawka320Band0BoxCap560511 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560511_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_14_valid : leaf_relativeHlawka320Band0BoxCap560511_14.Valid model_relativeHlawka320Band0BoxCap560511 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560511_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_15_valid : leaf_relativeHlawka320Band0BoxCap560511_15.Valid model_relativeHlawka320Band0BoxCap560511 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560511_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_16_valid : leaf_relativeHlawka320Band0BoxCap560511_16.Valid model_relativeHlawka320Band0BoxCap560511 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560511_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_17_valid : leaf_relativeHlawka320Band0BoxCap560511_17.Valid model_relativeHlawka320Band0BoxCap560511 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560511_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_18_valid : leaf_relativeHlawka320Band0BoxCap560511_18.Valid model_relativeHlawka320Band0BoxCap560511 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560511_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_19_valid : leaf_relativeHlawka320Band0BoxCap560511_19.Valid model_relativeHlawka320Band0BoxCap560511 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560511_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_20_valid : leaf_relativeHlawka320Band0BoxCap560511_20.Valid model_relativeHlawka320Band0BoxCap560511 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560511_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_21_valid : leaf_relativeHlawka320Band0BoxCap560511_21.Valid model_relativeHlawka320Band0BoxCap560511 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560511_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_22_valid : leaf_relativeHlawka320Band0BoxCap560511_22.Valid model_relativeHlawka320Band0BoxCap560511 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560511_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_23_valid : leaf_relativeHlawka320Band0BoxCap560511_23.Valid model_relativeHlawka320Band0BoxCap560511 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560511_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_24_valid : leaf_relativeHlawka320Band0BoxCap560511_24.Valid model_relativeHlawka320Band0BoxCap560511 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560511_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_25_valid : leaf_relativeHlawka320Band0BoxCap560511_25.Valid model_relativeHlawka320Band0BoxCap560511 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560511_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560511_26_valid : leaf_relativeHlawka320Band0BoxCap560511_26.Valid model_relativeHlawka320Band0BoxCap560511 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560511) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560511_26 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560511 : tree_relativeHlawka320Band0BoxCap560511.Valid model_relativeHlawka320Band0BoxCap560511 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560511_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560511_1_valid,leaf_relativeHlawka320Band0BoxCap560511_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560511_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560511_4_valid,leaf_relativeHlawka320Band0BoxCap560511_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560511_6_valid,leaf_relativeHlawka320Band0BoxCap560511_7_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560511_8_valid,⟨leaf_relativeHlawka320Band0BoxCap560511_9_valid,leaf_relativeHlawka320Band0BoxCap560511_10_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560511_11_valid,⟨leaf_relativeHlawka320Band0BoxCap560511_12_valid,leaf_relativeHlawka320Band0BoxCap560511_13_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560511_14_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560511_15_valid,leaf_relativeHlawka320Band0BoxCap560511_16_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560511_17_valid,leaf_relativeHlawka320Band0BoxCap560511_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560511_19_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560511_20_valid,leaf_relativeHlawka320Band0BoxCap560511_21_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560511_22_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560511_23_valid,leaf_relativeHlawka320Band0BoxCap560511_24_valid⟩,leaf_relativeHlawka320Band0BoxCap560511_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560511_26_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560511 (p : ℝ) (hpa : (2057/640 : ℝ)≤p) (hpb : p≤(1029/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120122857/102850000 : ℝ) (26865693/11687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560511.orders model_relativeHlawka320Band0BoxCap560511.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560511,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560511.orders model_relativeHlawka320Band0BoxCap560511.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560511.orders model_relativeHlawka320Band0BoxCap560511.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560511.caps j).Valid (2057/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560510_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560510_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560511.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560511.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560511,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560511.signs i (model_relativeHlawka320Band0BoxCap560511.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560511 p (2057/640 : ℝ) (1029/320:ℚ) (1029/709:ℚ) supportGridRelative1029d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1029d320n128,support_relativeHlawka320Band0BoxCap560511,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560511 valid_relativeHlawka320Band0BoxCap560511
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2057/640 : ℝ)≤p) (hb : p≤(1029/320 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (120122857/102850000 : ℝ) (26865693/11687500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560510 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560511 p ha hb X h he ht

#print axioms solution
