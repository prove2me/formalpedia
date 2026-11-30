-- Prove2me | solution 1 for Hlawka330.b1r65
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:54:22.896499+00:00
-- url     : https://prove2.me/submissions/27f4c807-deec-4fda-8052-2297ea961bf6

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

def gridExponentsRelative271d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111028599918, 10111028599921), (10222418285679, 10222418285682), (10334167440449, 10334167440452),
  (10446274466941, 10446274466944), (10558737787035, 10558737787038), (10671555841398, 10671555841401), (10784727089129, 10784727089132),
  (10898250007401, 10898250007404), (11012123091123, 11012123091126), (11126344852597, 11126344852600), (11240913821199, 11240913821202),
  (11355828543061, 11355828543064), (11471087580757, 11471087580760), (11586689513006, 11586689513009), (11702632934377, 11702632934380),
  (11818916455000, 11818916455003), (11935538700291, 11935538700294), (12052498310677, 12052498310680), (12169793941329, 12169793941332),
  (12287424261904, 12287424261907), (12405387956294, 12405387956297), (12523683722377, 12523683722380), (12642310271773, 12642310271776),
  (12761266329617, 12761266329620), (12880550634320, 12880550634323), (13000161937351, 13000161937354), (13120099003014, 13120099003017),
  (13240360608238, 13240360608241), (13360945542363, 13360945542366), (13481852606939, 13481852606942), (13603080615528, 13603080615531),
  (13724628393501, 13724628393504), (13846494777857, 13846494777860), (13968678617029, 13968678617032), (14091178770706, 14091178770709),
  (14213994109652, 14213994109655), (14337123515531, 14337123515534), (14460565880741, 14460565880744), (14584320108239, 14584320108242),
  (14708385111387, 14708385111390), (14832759813782, 14832759813785), (14957443149108, 14957443149111), (15082434060977, 15082434060980),
  (15207731502783, 15207731502786), (15333334437552, 15333334437555), (15459241837798, 15459241837801), (15585452685385, 15585452685388),
  (15711965971387, 15711965971390), (15838780695952, 15838780695955), (15965895868171, 15965895868174), (16093310505949, 16093310505952),
  (16221023635873, 16221023635876), (16349034293095, 16349034293098), (16477341521202, 16477341521205), (16605944372101, 16605944372104),
  (16734841905901, 16734841905904), (16864033190795, 16864033190798), (16993517302951, 16993517302954), (17123293326398, 17123293326401),
  (17253360352920, 17253360352923), (17383717481947, 17383717481950), (17514363820452, 17514363820455), (17645298482847, 17645298482850),
  (17776520590885, 17776520590888), (17908029273558, 17908029273561), (18039823667003, 18039823667006), (18171902914404, 18171902914407),
  (18304266165900, 18304266165903), (18436912578495, 18436912578498), (18569841315965, 18569841315968), (18703051548771, 18703051548774),
  (18836542453972, 18836542453975), (18970313215141, 18970313215144), (19104363022279, 19104363022282), (19238691071734, 19238691071737),
  (19373296566121, 19373296566124), (19508178714241, 19508178714244), (19643336731003, 19643336731006), (19778769837350, 19778769837353),
  (19914477260181, 19914477260184), (20050458232277, 20050458232280), (20186711992231, 20186711992234), (20323237784373, 20323237784376),
  (20460034858703, 20460034858706), (20597102470817, 20597102470820), (20734439881847, 20734439881850), (20872046358387, 20872046358390),
  (21009921172429, 21009921172432), (21148063601301, 21148063601304), (21286472927602, 21286472927605), (21425148439139, 21425148439142),
  (21564089428864, 21564089428867), (21703295194819, 21703295194822), (21842765040071, 21842765040074), (21982498272654, 21982498272657),
  (22122494205517, 22122494205520), (22262752156459, 22262752156462), (22403271448081, 22403271448084), (22544051407724, 22544051407727),
  (22685091367424, 22685091367427), (22826390663848, 22826390663851), (22967948638251, 22967948638254), (23109764636419, 23109764636422),
  (23251838008620, 23251838008623), (23394168109556, 23394168109559), (23536754298311, 23536754298314), (23679595938302, 23679595938305),
  (23822692397236, 23822692397239), (23966043047057, 23966043047060), (24109647263905, 24109647263908), (24253504428067, 24253504428070),
  (24397613923935, 24397613923938), (24541975139959, 24541975139962), (24686587468604, 24686587468607), (24831450306311, 24831450306314),
  (24976563053448, 24976563053451), (25121925114274, 25121925114277), (25267535896897, 25267535896900), (25413394813231, 25413394813234),
  (25559501278957, 25559501278960), (25705854713487, 25705854713490), (25852454539921, 25852454539924), (25999300185012, 25999300185015),
  (26146391079126, 26146391079129), (26293726656208, 26293726656211), (26441306353741, 26441306353744), (26589129612714, 26589129612717),
  (26737195877585, 26737195877588)
]

def supportGridRelative271d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative271d80n128[i.val]!⟩

theorem supportGridValidRelative271d80n128 : supportGridRelative271d80n128.Valid (271/191:ℚ) (271/191:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (541/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2275217724087/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1563885530377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12275217724087/10000000000000 : ℝ) ^ (541/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12275217724087/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(541/160:ℚ)) ⟨12275217724087, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (216235988351/156250000000 : ℝ) ^ (541/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(216235988351/156250000000:ℚ)) (y:=(3:ℚ)) (p:=(541/160:ℚ)) ⟨216235988351, 156250000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (541/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(278303423/226543750:ℚ),(9809701431/4530875000:ℚ),(720403/1000000:ℚ),(2275217724087/10000000000000:ℚ),(1563885530377/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0650_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(156250000073/156250000000:ℚ),(217217/20000000:ℚ),(52269/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0650_0_valid : cap_relativeHlawka330Band1Box0650_0.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0650_0) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0650_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000447/2000000000000:ℚ),(52269/25000000:ℚ),(52269/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0650_1_valid : cap_relativeHlawka330Band1Box0650_1.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0650_1) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0650_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(156250000073/156250000000:ℚ),(52269/25000000:ℚ),(217217/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0650_2_valid : cap_relativeHlawka330Band1Box0650_2.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0650_2) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0650_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247259347459/1250000000000:ℚ),(104473/50000000:ℚ),(981547/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0650_3_valid : cap_relativeHlawka330Band1Box0650_3.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0650_3) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0650_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247259347459/1250000000000:ℚ),(1085413/100000000:ℚ),(981547/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0650_4_valid : cap_relativeHlawka330Band1Box0650_4.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0650_4) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0650_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(156250000073/156250000000:ℚ),(217217/20000000:ℚ),(217217/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0650_5_valid : cap_relativeHlawka330Band1Box0650_5.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0650_5) (p:=(541/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0650_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1247259347459/1250000000000:ℚ),(981547/50000000:ℚ),(1085413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0650_6_valid : cap_relativeHlawka330Band1Box0650_6.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0650_6) (p:=(541/160:ℚ)) (caps:=![⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0650_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247259347459/1250000000000:ℚ),(981547/50000000:ℚ),(104473/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0650_7_valid : cap_relativeHlawka330Band1Box0650_7.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0650_7) (p:=(541/160:ℚ)) (caps:=![⟨(8839485373/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(8839485373/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0650_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4978089153249/5000000000000:ℚ),(1961879/100000000:ℚ),(1961879/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0650_8_valid : cap_relativeHlawka330Band1Box0650_8.Valid (541/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0650_8) (p:=(541/160:ℚ)) (caps:=![⟨(8839485373/10000000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(8839485373/10000000000000:ℚ),(23026326743/2500000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(8839485373/10000000000000:ℚ)⟩,⟨(23026326743/2500000000000:ℚ),(23026326743/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0650 : ChartReplay 128 71 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n128 (by decide) (271/191:ℚ) 33278015202217032567281645378960168947165171526475919136404796185772621429712704253542804007002680846137113031919762239979235084583166353595727459273325087620394561398975467686712058528888807011870203208270859262539657215872418593702392366651742891746061540275696585057069189386362279853656060005537098922430909183322975380572891863549439927085270993480087028214466283399464395900456814246312201469317313986879661666173040035699082325970916026875990134785195589263716782049661766806992689048380463862211303712931441429090881612417359031131166284325047148563755627882331404504980695023588422828367141493214281023876028317211732456805118722523091321459642855798101437944390659919017382107457094362827397293917395344885558142535883159642536122304890476340133473869719527179664183111350579006232871719273515773662793848655476288126551513313844300021307747557398151805762395596724668236714575451098507504034642919848076276503847446763690340485505504170262201067311307632469740731771788725527439818238724047716940755289831892142072994779594859159750364891825874978483522652711337030598332211174950731817090858624720765427655684077537237769116396760696410119902931411039282737000683527365922107180611726023043404071219290142311931865913184356600037619758508791128277297834984681816611444566500841174423672589279129411389942099986146004602762360533199546779841567808236897046914716434274009437566652851122552121985610133071401450405168391270928540522979029799124423073386695604203581721644194034509418822078317001937708169196894372275874656357075443386345652695321662294091005670398007222752047494931204535223881277667365455624791028408403716245167860401953681295595981134748319008983101375548888429799514483411122090100424142867934283123302530055290512387346393612098049828026986309387749922236630654242773593351469594015983350403973191185223012 j.val
  caps := ![cap_relativeHlawka330Band1Box0650_0,cap_relativeHlawka330Band1Box0650_1,cap_relativeHlawka330Band1Box0650_2,cap_relativeHlawka330Band1Box0650_3,cap_relativeHlawka330Band1Box0650_4,cap_relativeHlawka330Band1Box0650_5,cap_relativeHlawka330Band1Box0650_6,cap_relativeHlawka330Band1Box0650_7,cap_relativeHlawka330Band1Box0650_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0650_0 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3794508186113397527735813018122820892186205762126036696261566781382398194011243650665438183775999231633689872685638183047419788220663437741279790411598550833563892671263092236902844603570765747585034364638081809916897746525053689247194983265681664 (-3960338237629089301877299/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_1 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3791716788571433342401183069560669816055616868994302514546263628124218413706099889055299518034872638453823073017110891612714840476826828141512605270542472701595103907028904244535203833681221313704866611982436784713221808564537488651083609508364544 (-989356202043075194024553/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_2 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3785747457025848633995599740306732723986423498912789057727364342015034451049794218897401675933301003840229257523941392487829061438744854531393065604723270934659526574506114864109181104758855386134484893148390674432859801300250289014133059368964226 (-987798664378765484353601/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_3 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3794098519976677675341995049538949583483238750123470609252830333664167465097882936500068539037696624998775587780604867857019860380789599092291504573878351395363614452042227914982123378482195928775377863550902906420961701621651387167828462290551045 (-989977655432963629990803/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_4 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3793793875067275863192583006289330435684684450072043996947861889631325094362505703231886689942089816101568066911951992108425928582873886348054287313155534831646456382548464085060465736645254688462553416765789958758772694165219599885501758262427905 (-395959269243523137770579/90617500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_5 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3792513199545260417727449684410208015580776918187257752841073396845825477230561530663907490410969562844140965984714707820844569735973209688797760933060430381387559791556412270080102181614394635730891113517541540004874183379852215025074968053629185 (-791651210272800234272079/181235000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_6 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3793639338623407014566597401895285315442184567222973975977795933741074529544468486051869917903314023229813758235570806025610583970190710238014836445825851222531791754572940847163735094643058972854437115049245104003369387998080995789230204443955328 (-494928920829706984330089/113271875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_7 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3794121805933330016971278601356277696890483383236922198796968304025852913924634190929633402337383160784627753562225826170225649992604627075612293451433135936141175710194337180612085770374466696604233422675081142777917489329163442844293800830124289 (-3959934928779163324636509/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_8 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3793479019760772672565508488295636329423864079748216010579504678080847290529018396745284012755515206630378368879748862220162727629633694492654199935143460000749766750338354454908324663682320807137947386113173758852584526314222806907808076052439168 (-395926405271525869057269/90617500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_9 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3793575263172216471125621832966162446545219766709368440556009228466683107747748437189407814429769538205106747459273688544707278485974682803139755521954222407479237162607074777678282305520495100097177336454567610830571517206824819695668317500350594 (-494920574737955219464613/113271875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_10 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3794349325878920538380493194363687960514839522076888304377145309636612735826351248761210076625347446214702039472441691527990959285693893434274729405561136462431611242014294424422555887226515722731190897640449713349989310904621866597538592703332609 (-3960172389944543236796703/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_11 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3792999313425576328670774475616079175344299838783644856566805439000004327846387750543963809123559849995810639845396483556360075663106187972484055474448668322363579608328395287446432407591100489053324280491966105751576727203035674078313378254045312 (-1583505362835154345473/362470000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_12 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3794901182214035748388923128804198077711154832027691940473098984701880803819926287851411438450367466958885099263928943130462535001980809384720880943263657135094837685418314507363386103580619271316923573856407380995464440984132396227850436724605184 (-1980374186712006144008547/453087500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0650_13 : ReplayLeaf 71 9 := (decodeReplayLeaf 16 3793821224345223000093833290489203286407046577425210146124672544151675221405850623272833527817516133048411389571340566419281364959622160535494532386518480493717197001875555776116596279971738181003825900951016661202663726251716643296643623035285634 (-989905309406703498224077/226543750000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0650 : ChartTree 71 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band1Box0650_0)
          (.leaf leaf_relativeHlawka330Band1Box0650_1))
        (.leaf leaf_relativeHlawka330Band1Box0650_2))
      (.leaf leaf_relativeHlawka330Band1Box0650_3))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0650_4)
              (.leaf leaf_relativeHlawka330Band1Box0650_5))
            (.leaf leaf_relativeHlawka330Band1Box0650_6))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0650_7)
            (.leaf leaf_relativeHlawka330Band1Box0650_8)))
        (.leaf leaf_relativeHlawka330Band1Box0650_9))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0650_10)
            (.leaf leaf_relativeHlawka330Band1Box0650_11))
          (.leaf leaf_relativeHlawka330Band1Box0650_12))
        (.leaf leaf_relativeHlawka330Band1Box0650_13)))

private def supportIndex_relativeHlawka330Band1Box0650 {n : ℕ} (start : ℕ) (h : start+n≤71)
    (j : Fin n) : Fin 71 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0650_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0650.support (supportIndex_relativeHlawka330Band1Box0650 0 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0650_through71 : ∀ j : Fin 7, ((model_relativeHlawka330Band1Box0650.support (supportIndex_relativeHlawka330Band1Box0650 64 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0650 : ∀ j, ((model_relativeHlawka330Band1Box0650.support j).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0650 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0650_through64 a
    rwa [hEq] at hValid
  by_cases ht71 : j.val<71
  · let a : Fin 7 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0650 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0650_through71 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0650_0_valid : leaf_relativeHlawka330Band1Box0650_0.Valid model_relativeHlawka330Band1Box0650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band1Box0650_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_1_valid : leaf_relativeHlawka330Band1Box0650_1.Valid model_relativeHlawka330Band1Box0650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0650_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_2_valid : leaf_relativeHlawka330Band1Box0650_2.Valid model_relativeHlawka330Band1Box0650 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0650_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_3_valid : leaf_relativeHlawka330Band1Box0650_3.Valid model_relativeHlawka330Band1Box0650 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0650_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_4_valid : leaf_relativeHlawka330Band1Box0650_4.Valid model_relativeHlawka330Band1Box0650 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0650_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_5_valid : leaf_relativeHlawka330Band1Box0650_5.Valid model_relativeHlawka330Band1Box0650 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0650_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_6_valid : leaf_relativeHlawka330Band1Box0650_6.Valid model_relativeHlawka330Band1Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0650_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_7_valid : leaf_relativeHlawka330Band1Box0650_7.Valid model_relativeHlawka330Band1Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0650_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_8_valid : leaf_relativeHlawka330Band1Box0650_8.Valid model_relativeHlawka330Band1Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0650_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_9_valid : leaf_relativeHlawka330Band1Box0650_9.Valid model_relativeHlawka330Band1Box0650 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0650_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_10_valid : leaf_relativeHlawka330Band1Box0650_10.Valid model_relativeHlawka330Band1Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0650_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_11_valid : leaf_relativeHlawka330Band1Box0650_11.Valid model_relativeHlawka330Band1Box0650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0650_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_12_valid : leaf_relativeHlawka330Band1Box0650_12.Valid model_relativeHlawka330Band1Box0650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0650_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0650_13_valid : leaf_relativeHlawka330Band1Box0650_13.Valid model_relativeHlawka330Band1Box0650 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0650) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0650_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0650 : tree_relativeHlawka330Band1Box0650.Valid model_relativeHlawka330Band1Box0650 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0650_0_valid,leaf_relativeHlawka330Band1Box0650_1_valid⟩,leaf_relativeHlawka330Band1Box0650_2_valid⟩,leaf_relativeHlawka330Band1Box0650_3_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0650_4_valid,leaf_relativeHlawka330Band1Box0650_5_valid⟩,leaf_relativeHlawka330Band1Box0650_6_valid⟩,⟨leaf_relativeHlawka330Band1Box0650_7_valid,leaf_relativeHlawka330Band1Box0650_8_valid⟩⟩,leaf_relativeHlawka330Band1Box0650_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0650_10_valid,leaf_relativeHlawka330Band1Box0650_11_valid⟩,leaf_relativeHlawka330Band1Box0650_12_valid⟩,leaf_relativeHlawka330Band1Box0650_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0650 (p : ℝ) (hpa : (541/160 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (278303423/226543750 : ℝ) (9809701431/4530875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0650.orders model_relativeHlawka330Band1Box0650.signs := by
    simpa only [model_relativeHlawka330Band1Box0650,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0650.orders model_relativeHlawka330Band1Box0650.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0650.orders model_relativeHlawka330Band1Box0650.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0650.caps j).Valid (541/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0650_0_valid
    · exact cap_relativeHlawka330Band1Box0650_1_valid
    · exact cap_relativeHlawka330Band1Box0650_2_valid
    · exact cap_relativeHlawka330Band1Box0650_3_valid
    · exact cap_relativeHlawka330Band1Box0650_4_valid
    · exact cap_relativeHlawka330Band1Box0650_5_valid
    · exact cap_relativeHlawka330Band1Box0650_6_valid
    · exact cap_relativeHlawka330Band1Box0650_7_valid
    · exact cap_relativeHlawka330Band1Box0650_8_valid
  have hExtra : model_relativeHlawka330Band1Box0650.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0650.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0650,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0650.signs i (model_relativeHlawka330Band1Box0650.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0650 p (541/160 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n128,support_relativeHlawka330Band1Box0650,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0650 valid_relativeHlawka330Band1Box0650
private def model_relativeHlawka330Band1Box0651 : ChartReplay 128 111 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n128 (by decide) (271/191:ℚ) 114566632689059057436455873308165457267821729157928337980929665630626942692998103228882345003519513963874958989772406165045039540399008599381924403683255278311042863798861419236675251122639094430633687156534387277880509448505524627509038060684807439355055937996518903032639615868779748387303488244928046614435191285912122431075979341723988432220710387624475030455417150176195335807375666874615286570743612539642747290470725169818005089680639034789203428657562837664117381477102285483627007653154301324235498107140202412421549811679118715341303854081874337030576181648753063764296766542666737156116642612708671442620320074665028896784219484294760081763485767443053343703390442587072224759702928828625899821307396601212597654903495716128560528519524394299609393905957813869648614063306441758995961249822286238807426166488395703128656399352745766538841167091210549632228849960504245695723384279240142732618267917799594559451985394200531115100006026096717111547885152288858147109442858977253406476319877115679250401490691549036638222628740203624106193493325455535049448649472134767863193753167720044229531325221616170878061097981907938928357896996893729296409828825353363071417029798386758946857715532059937151417326228125100876881529003035515522888909548194011678941355546382678274229526228597689625582066383618173212368421373595500592762827407141374169488135628733294996270006891370413409442021778715946470857052114731449260544373964039817846807705711044668194641534222247565458349757663080918547165006190374847541049539076831136788949777230349490428584675427347544996807130752670164869186098853398780352030219236171327374816708762525487948406886870360392303181949818198317097156699490878212229275029007152772489694341423653499947430295935363905386485157221655948378189280842379722465501488318694688265953788411758109811081724413559915778736040605531431764050117317863800423840478654074379617008188935057195632402762159113794614229867302586912245825854589461549204337526374188884926498859958875913327293974820227687146095797709248696470718027072966324789505167614335461019733688409217444378925391107499497778132370653332907010511735227229174567299551397801842151964366835817837876179606752613881093507552668490263642640973988833442784595283803234680082127751166302135299301131778709403185244600331060835375546912155603005585354778686281678199771178798765922424687008189976858169012318097503564961794467109452808790485416992887301731306376757338972751226240743039393111586844667557306815667620730942438723027232691243490910523145835312206831747392794796030498815045040060250100617127336465991033683893574054177278501777769691731037444616510647902243300554417963970606156871594377320079775198406405199999512881247272361483824086381073622415583189093233725811785447878649810836671119000611690946636222023960457274722858055938177178371018584908488792318021360573469170950719211324 j.val
  caps := ![cap_relativeHlawka330Band1Box0650_1,cap_relativeHlawka330Band1Box0650_0,cap_relativeHlawka330Band1Box0650_7,cap_relativeHlawka330Band1Box0650_3,cap_relativeHlawka330Band1Box0650_8,cap_relativeHlawka330Band1Box0650_4,cap_relativeHlawka330Band1Box0650_5,cap_relativeHlawka330Band1Box0650_2,cap_relativeHlawka330Band1Box0650_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0651_0 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3794428899254281767996707938059387644269505308929883940974813205152898277279839621750118526011572838274170463657446904317599523465595658926936946404054763177010213151542799330213411478907373116149039114529444301484512026078592223215370778172408064 (-3960255476586767712657299/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_1 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3794258291853753275007515118802153455066995540289085030741940523660054664635534522091576544234884100030254115492351003422572331931497466214155728460680800882701824089362150535789094735973838357890037921883975061241636965779268202683918418409898242 (-3960077376452585962802299/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_2 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3794472371582752146039549359662651055007718273836295226414407739688163565025248306649438720220199227782977209762617004212536775280590464538244275333357615042602939996658703981155900016893241195414511284841873966176121045252079717955791310900379904 (-3960300866761198493764203/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_3 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3794248420066760672407191512035042784669330178618988250074924730468180996561085389586378762449264815174985836981018502098140319866375042676770485861375497562182250836410379356607877056948124092571287757542120592814478627069423368352684682211705090 (-990016767460558253542053/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_4 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3794250842431378517479405692159548154570095458578203420506039525031125332105201972884335947516751336432435727102796809135074018692729823891690750017307457525593583152557644775996990540809040450074285102176447684403754950951806122409005302917841153 (-3960069609969516533074799/906175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_5 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3794237662684101436844646084888840799416198551661627275171420248492772058074655295805701803651681451339868706919331171110443268928346438315812555668765652187675672263938073197083541249081841489830599787458074213740974159896319709458265825250328833 (-247503491510098676327619/56635937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_6 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3793264757703253717580739252391958853628678599161751529408612385100560938550627650759284347390389580848761964238469864439501435423987919696116367105524918046999701954404948008131234337896028419170040304579186226290705412426282484718745064150614272 (-791808086339433635295079/181235000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_7 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3793246316475838193227564125929910241895255180198811531519701727870070990014422478293428937637079615395935949845664162074068030609193349883437041963864155737989673473475801526061133990201717946039708364050011498840067073535835849964978174625530114 (-791804228429821465969617/181235000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_8 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3793434245085733520249728568483724569708358708946808768978713768762141799746019763385411438454845034856383084999743437416484223570978407404321354876773013009737108415227242198225170540723022613947333195123311933075196033664235158509081193618817280 (-791843456456783860111617/181235000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_9 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3793533718316668048456010198179959091478192314742116904844232764001435068321613522150930120108694667282472415353100268229825648335829446045187606443752960974960044351933676903278473322587075779614068303492161993094127652303569415974754006760374530 (-1979660562171817022963547/453087500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_10 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3794152437124630923921746992857391676159956986664891835959217543432398771917995521893427819640033766723570359119688380653710702173723232257106736211893702403399029918727503355680032846698517040435163742347812768669298194325548962332113766634115202 (-989991732091229643802053/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_11 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3794707835842413995251763367718970889017287217159788181143918501147516839375095700806887191236241372387104660786935546390254773778044236481608527096385612212650078952097576110488297140688675778653874177567930823379569557774932725195215462573752582 (-990136684033602910859553/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_12 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3794851823279073315641019135299826307224116516878248977418504745645346103956065916925836898501805831622724416450004180455677501077827457677756444500598910271040511436173685418393024930365028231832129608658991932102808938171184597922426815511740673 (-990174228861403332659553/226543750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0651_13 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3789647125451034126859039006096181325814814070748195400549191714837788837486078588720608382071083317449550747712016904524104312716745879939538743980657465744327517050250574135685493816059523114972475265548970380852498246484497763449253757618700418 (-988816183733982757744077/226543750000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0651 : ChartTree 111 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0651_0)
            (.leaf leaf_relativeHlawka330Band1Box0651_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0651_2)
            (.leaf leaf_relativeHlawka330Band1Box0651_3)))
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0651_4)
            (.leaf leaf_relativeHlawka330Band1Box0651_5))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0651_6)
              (.leaf leaf_relativeHlawka330Band1Box0651_7))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0651_8)
              (.leaf leaf_relativeHlawka330Band1Box0651_9)))))
      (.leaf leaf_relativeHlawka330Band1Box0651_10))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band1Box0651_11)
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band1Box0651_12)
        (.leaf leaf_relativeHlawka330Band1Box0651_13)))

private def supportIndex_relativeHlawka330Band1Box0651 {n : ℕ} (start : ℕ) (h : start+n≤111)
    (j : Fin n) : Fin 111 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0651_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0651.support (supportIndex_relativeHlawka330Band1Box0651 0 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0651_through111 : ∀ j : Fin 47, ((model_relativeHlawka330Band1Box0651.support (supportIndex_relativeHlawka330Band1Box0651 64 (by decide) j)).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0651 : ∀ j, ((model_relativeHlawka330Band1Box0651.support j).witness).Valid supportGridRelative271d80n128 (271/191:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0651 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0651_through64 a
    rwa [hEq] at hValid
  by_cases ht111 : j.val<111
  · let a : Fin 47 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0651 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0651_through111 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0651_0_valid : leaf_relativeHlawka330Band1Box0651_0.Valid model_relativeHlawka330Band1Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0651_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_1_valid : leaf_relativeHlawka330Band1Box0651_1.Valid model_relativeHlawka330Band1Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0651_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_2_valid : leaf_relativeHlawka330Band1Box0651_2.Valid model_relativeHlawka330Band1Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0651_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_3_valid : leaf_relativeHlawka330Band1Box0651_3.Valid model_relativeHlawka330Band1Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0651_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_4_valid : leaf_relativeHlawka330Band1Box0651_4.Valid model_relativeHlawka330Band1Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0651_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_5_valid : leaf_relativeHlawka330Band1Box0651_5.Valid model_relativeHlawka330Band1Box0651 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0651_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_6_valid : leaf_relativeHlawka330Band1Box0651_6.Valid model_relativeHlawka330Band1Box0651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0651_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_7_valid : leaf_relativeHlawka330Band1Box0651_7.Valid model_relativeHlawka330Band1Box0651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0651_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_8_valid : leaf_relativeHlawka330Band1Box0651_8.Valid model_relativeHlawka330Band1Box0651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0651_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_9_valid : leaf_relativeHlawka330Band1Box0651_9.Valid model_relativeHlawka330Band1Box0651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0651_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_10_valid : leaf_relativeHlawka330Band1Box0651_10.Valid model_relativeHlawka330Band1Box0651 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0651_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_11_valid : leaf_relativeHlawka330Band1Box0651_11.Valid model_relativeHlawka330Band1Box0651 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0651_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_12_valid : leaf_relativeHlawka330Band1Box0651_12.Valid model_relativeHlawka330Band1Box0651 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0651_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0651_13_valid : leaf_relativeHlawka330Band1Box0651_13.Valid model_relativeHlawka330Band1Box0651 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0651) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0651_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0651 : tree_relativeHlawka330Band1Box0651.Valid model_relativeHlawka330Band1Box0651 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0651_0_valid,leaf_relativeHlawka330Band1Box0651_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0651_2_valid,leaf_relativeHlawka330Band1Box0651_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0651_4_valid,leaf_relativeHlawka330Band1Box0651_5_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0651_6_valid,leaf_relativeHlawka330Band1Box0651_7_valid⟩,⟨leaf_relativeHlawka330Band1Box0651_8_valid,leaf_relativeHlawka330Band1Box0651_9_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0651_10_valid⟩,⟨leaf_relativeHlawka330Band1Box0651_11_valid,⟨leaf_relativeHlawka330Band1Box0651_12_valid,leaf_relativeHlawka330Band1Box0651_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0651 (p : ℝ) (hpa : (541/160 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (278303423/226543750 : ℝ) (9809701431/4530875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0651.orders model_relativeHlawka330Band1Box0651.signs := by
    simpa only [model_relativeHlawka330Band1Box0651,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0651.orders model_relativeHlawka330Band1Box0651.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0651.orders model_relativeHlawka330Band1Box0651.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0651.caps j).Valid (541/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0650_1_valid
    · exact cap_relativeHlawka330Band1Box0650_0_valid
    · exact cap_relativeHlawka330Band1Box0650_7_valid
    · exact cap_relativeHlawka330Band1Box0650_3_valid
    · exact cap_relativeHlawka330Band1Box0650_8_valid
    · exact cap_relativeHlawka330Band1Box0650_4_valid
    · exact cap_relativeHlawka330Band1Box0650_5_valid
    · exact cap_relativeHlawka330Band1Box0650_2_valid
    · exact cap_relativeHlawka330Band1Box0650_6_valid
  have hExtra : model_relativeHlawka330Band1Box0651.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0651.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0651,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0651.signs i (model_relativeHlawka330Band1Box0651.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0651 p (541/160 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n128,support_relativeHlawka330Band1Box0651,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0651 valid_relativeHlawka330Band1Box0651
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (541/160 : ℝ)≤p) (hb : p≤(271/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (278303423/226543750 : ℝ) (9809701431/4530875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0650 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0651 p ha hb X h he ht

#print axioms solution
