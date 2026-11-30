-- Prove2me | solution 1 for Hlawka330.b0r100
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:57:43.634619+00:00
-- url     : https://prove2.me/submissions/5c3d95a8-e99c-4eca-91a9-036febfa3c68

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

def gridExponentsRelative67d20n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111554527227, 10111554527230), (10223477649556, 10223477649559), (10335767735467, 10335767735470),
  (10448423173084, 10448423173087), (10561442369790, 10561442369793), (10674823751849, 10674823751852), (10788565764050, 10788565764053),
  (10902666869347, 10902666869350), (11017125548516, 11017125548519), (11131940299822, 11131940299825), (11247109638690, 11247109638693),
  (11362632097386, 11362632097389), (11478506224710, 11478506224713), (11594730585690, 11594730585693), (11711303761289, 11711303761292),
  (11828224348120, 11828224348123), (11945490958160, 11945490958163), (12063102218483, 12063102218486), (12181056770988, 12181056770991),
  (12299353272145, 12299353272148), (12417990392736, 12417990392739), (12536966817608, 12536966817611), (12656281245433, 12656281245436),
  (12775932388473, 12775932388476), (12895918972347, 12895918972350), (13016239735805, 13016239735808), (13136893430512, 13136893430515),
  (13257878820831, 13257878820834), (13379194683611, 13379194683614), (13500839807988, 13500839807991), (13622812995178, 13622812995181),
  (13745113058283, 13745113058286), (13867738822104, 13867738822107), (13990689122948, 13990689122951), (14113962808445, 14113962808448),
  (14237558737375, 14237558737378), (14361475779485, 14361475779488), (14485712815324, 14485712815327), (14610268736070, 14610268736073),
  (14735142443371, 14735142443374), (14860332849180, 14860332849183), (14985838875600, 14985838875603), (15111659454730, 15111659454733),
  (15237793528514, 15237793528517), (15364240048593, 15364240048596), (15490997976162, 15490997976165), (15618066281827, 15618066281830),
  (15745443945467, 15745443945470), (15873129956097, 15873129956100), (16001123311737, 16001123311740), (16129423019281, 16129423019284),
  (16258028094367, 16258028094370), (16386937561256, 16386937561259), (16516150452704, 16516150452707), (16645665809848, 16645665809851),
  (16775482682082, 16775482682085), (16905600126943, 16905600126946), (17036017210001, 17036017210004), (17166733004743, 17166733004746),
  (17297746592466, 17297746592469), (17429057062172, 17429057062175), (17560663510457, 17560663510460), (17692565041416, 17692565041419),
  (17824760766533, 17824760766536), (17957249804591, 17957249804594), (18090031281565, 18090031281568), (18223104330536, 18223104330539),
  (18356468091590, 18356468091593), (18490121711728, 18490121711731), (18624064344776, 18624064344779), (18758295151297, 18758295151300),
  (18892813298502, 18892813298505), (19027617960165, 19027617960168), (19162708316539, 19162708316542), (19298083554274, 19298083554277),
  (19433742866335, 19433742866338), (19569685451919, 19569685451922), (19705910516385, 19705910516388), (19842417271169, 19842417271172),
  (19979204933711, 19979204933714), (20116272727381, 20116272727384), (20253619881407, 20253619881410), (20391245630800, 20391245630803),
  (20529149216286, 20529149216289), (20667329884236, 20667329884239), (20805786886596, 20805786886599), (20944519480822, 20944519480825),
  (21083526929815, 21083526929818), (21222808501851, 21222808501854), (21362363470522, 21362363470525), (21502191114672, 21502191114675),
  (21642290718334, 21642290718337), (21782661570669, 21782661570672), (21923302965910, 21923302965913), (22064214203298, 22064214203301),
  (22205394587026, 22205394587029), (22346843426185, 22346843426188), (22488560034703, 22488560034706), (22630543731293, 22630543731296),
  (22772793839397, 22772793839400), (22915309687136, 22915309687139), (23058090607252, 23058090607255), (23201135937060, 23201135937063),
  (23344445018396, 23344445018399), (23488017197568, 23488017197571), (23631851825303, 23631851825306), (23775948256702, 23775948256705),
  (23920305851190, 23920305851193), (24064923972471, 24064923972474), (24209801988478, 24209801988481), (24354939271331, 24354939271334),
  (24500335197289, 24500335197292), (24645989146705, 24645989146708), (24791900503988, 24791900503991), (24938068657551, 24938068657554),
  (25084492999777, 25084492999780), (25231172926971, 25231172926974), (25378107839321, 25378107839324), (25525297140858, 25525297140861),
  (25672740239415, 25672740239418), (25820436546589, 25820436546592), (25968385477698, 25968385477701), (26116586451748, 26116586451751),
  (26265038891391, 26265038891394), (26413742222891, 26413742222894), (26562695876083, 26562695876086), (26711899284341, 26711899284344),
  (26861351884541, 26861351884544)
]

def supportGridRelative67d20n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative67d20n128[i.val]!⟩

theorem supportGridValidRelative67d20n128 : supportGridRelative67d20n128.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (107/32 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (92138853961/400000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1586151992223/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (492138853961/400000000000 : ℝ) ^ (107/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(492138853961/400000000000:ℚ)) (y:=(2:ℚ)) (p:=(107/32:ℚ)) ⟨492138853961, 400000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (217025364707/156250000000 : ℝ) ^ (107/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(217025364707/156250000000:ℚ)) (y:=(3:ℚ)) (p:=(107/32:ℚ)) ⟨217025364707, 156250000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (107/32 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(142957601/117700000:ℚ),(516510831/235400000:ℚ),(22401/31250:ℚ),(92138853961/400000000000:ℚ),(1586151992223/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box1000_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(114281/50000000:ℚ),(114281/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1000_0_valid : cap_relativeHlawka330Band0Box1000_0.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1000_0) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1000_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(114281/50000000:ℚ),(115669/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1000_1_valid : cap_relativeHlawka330Band0Box1000_1.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1000_1) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1000_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124709959993/125000000000:ℚ),(1042409/50000000:ℚ),(228409/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1000_2_valid : cap_relativeHlawka330Band0Box1000_2.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1000_2) (p:=(107/32:ℚ)) (caps:=![⟨(4778183897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1000_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115669/10000000:ℚ),(114281/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1000_3_valid : cap_relativeHlawka330Band0Box1000_3.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1000_3) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1000_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124709959993/125000000000:ℚ),(228409/100000000:ℚ),(1042409/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1000_4_valid : cap_relativeHlawka330Band0Box1000_4.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1000_4) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1000_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124709959993/125000000000:ℚ),(14449/1250000:ℚ),(1042409/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1000_5_valid : cap_relativeHlawka330Band0Box1000_5.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1000_5) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1000_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115669/10000000:ℚ),(115669/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1000_6_valid : cap_relativeHlawka330Band0Box1000_6.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1000_6) (p:=(107/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1000_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(124709959993/125000000000:ℚ),(1042409/50000000:ℚ),(14449/1250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1000_7_valid : cap_relativeHlawka330Band0Box1000_7.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1000_7) (p:=(107/32:ℚ)) (caps:=![⟨(4778183897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box1000_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1990725277171/2000000000000:ℚ),(208343/10000000:ℚ),(208343/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box1000_8_valid : cap_relativeHlawka330Band0Box1000_8.Valid (107/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box1000_8) (p:=(107/32:ℚ)) (caps:=![⟨(4778183897/5000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(4778183897/5000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(4778183897/5000000000000:ℚ)⟩,⟨(97020141569/10000000000000:ℚ),(97020141569/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box1000 : ChartReplay 128 93 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative67d20n128 (by decide) (67/47:ℚ) 24688812989083790202544112686204914329645412578839398771061009780956294041970702562050313545788629890787189706670016896421639676654060151375968509896031533651954773070749308283961697116432093430942801222960137635679279785356213263996418859423713038808809219846853599470629368100078205557799386906832683324007840639459117254705829701937351747132321276572807436957320496877586413572222057855618650333444649649979872244225388541457486927403467527123725408993882626972344872853456062064309758592264026047960952566780658477332415130362302664668106673790475886794887725793067400837421839306642799747954972744914594853326168361489137521685422952815847755976682248441005058305347544691981996503225337755643517099389448088568006809643899018738210209603139657484546301562050731324474509821168358859949175682921402219968785108159100820229866102302050638565042205376699483184572866073843240187359140377047963639420196980539256419239210388907248918777306121746212484147933682023713844345263269825570152079859265712665297158832755292629767983411258103708522536051446866045674863047755975361172369312454149478463047955817558130176788089077974787088045459180135001131100811556534010245371040623455719928782113663057237634318405914516771510504571445072553998494754293534930308507685876550750003488262672009781721338663559076535392860892338807731679928759300350752023816377809292882973489638539781412795896496413078460431333111571876933991432421065141312083222249182317458406981203090893719502831341977100171496570066123819866564318151944339981842850865007609078290386873799397161807642909136872507935888396944788543240820866976538847385892543135491177008053437557912958029507197071659280496558060763631639183297417552023617015017496783760949632368708997047679034224767980583661985633851778756104100520539028110900043081114360867924132582965959790078739170017450864745253301623582609675366253944582124697233001075969326499765936057608550640053934823442719112992927752411933654981102777171932469013404815322754231951953402702513627825988545508979822387517484088472759314963356437738883244391869162166489701665419197867161475585728815809400675869210246954257196547595231713950957616795225981721703013834778395754725704145990649884254178138994007568581904367163171998880523155650806318373496696032793499366912735226917739463150083253203471004657272096493433975304753525213644695992268525270241593358924192121256390342421856912528 j.val
  caps := ![cap_relativeHlawka330Band0Box1000_0,cap_relativeHlawka330Band0Box1000_1,cap_relativeHlawka330Band0Box1000_2,cap_relativeHlawka330Band0Box1000_3,cap_relativeHlawka330Band0Box1000_4,cap_relativeHlawka330Band0Box1000_5,cap_relativeHlawka330Band0Box1000_6,cap_relativeHlawka330Band0Box1000_7,cap_relativeHlawka330Band0Box1000_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box1000_0 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3721394944625821737604788056032991777247060342742725391381995076559710562803529688266395726288295862111736196496672938322459981859692252612986763436226114201133112121002065221788362738865771578177289134776610853426295874076704766139654886616629504 (-78825538751872616045161/18390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_1 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3720750751918969938183747874842669414620570141309288339772056162855410004398553228674381853511416413846536305799187461495332339947136504573593778524955067818623288958643520510446420322154471509319717291522053129717885172402066600619450472268726530 (-78811894024520717751411/18390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_2 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3719873986161840501544875443602512899623269289901804437214239506363367448740804904539759901029457604563021525365803801326672099236927227447110430839134799675629492455169629304598269487355042659735131458642410209695715060418835194699187328949584131 (-315173292033385879625303/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_3 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3711896696676292287709402961796070552112185587192672372033695411125059136412736675626032027191730497733298515169985172076231948832920160850024199883929003256712226396377967332025689127293260656698717051883760830457840711056344379531435443001389186 (-19656087842372606266759/4597656250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_4 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3722423381664367938167063417684042046089389767236410008146783755895506863201353220843961701167564125322903968109185612533760569532927525351010687239321087553081775024743060116907321712903576012594629379625649272950857994385073880233676800008814854 (-315389292582497355275627/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_5 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3721780595491810702149127283707426174002083666898831582946823843607941409122219526623736338201257455971311516814195910741830106622236626299040411696215325116254148493270165386111015521023008910450327072773645181647973555858390462950681625475055872 (-315334828282973558699697/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_6 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3720431051883231275443632425930973379401273303651827593629090045524603032297948279565461594751708607062205885770388888854108796059233968298028345004868859110039447138563902599640933623204040389649487806778476813417758603071558500875136220163248256 (-315220489003127142606877/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_7 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3721612202080449471080645195065701389622161857537984786814024156766544112574407791404599354283949409933827517726990608805889673777682336792452714460859928568216790720906896539155568123297295025539231339448604013330803704287571147552656956533932291 (-315320565720161613414057/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_8 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3722030255329073148017787592215829651650523064660844849011329479004873412646367533837892289351617601550128035656782356938610845575241744487100130410048480484421227533023671518470302833738987646760587077450161078054545522534286413031156323791044867 (-315355984470550015247829/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_9 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3720824412640908208068608987880155069491163132851259679929472192651372382840689767855964848316529377097786261712659220227800552660350999118380915105965893365688713579333212470740133271127424642888673930584626799197191318514270485271322334205477123 (-19703363559652500972207/4597656250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_10 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3721834226123519126620461565092811819360196421875955020641993925759279703392259784216625002357696394090137559467107274364154459961891232160199689432405282647873112607231445298657826692050479481282163168943321224454885133789016476740778990263214210 (-50454300200788039029/11770000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_11 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3722335968162661732893298498116273820035577328336411812875693521654971769389411653686206024300746342019316023193407864093794639524771813280611240723088615743554304641028163922060864674102104662119139264877042629212573021275197646779004722226823424 (-50461102236894016317/11770000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_12 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3721123978398691564950647955802298576310544338863559953214840610806409692831475568731476285625090005835973213990167750388828861526709867168807953094156322125676471175240890406049194639382333639761927707243597077709791085489844855602569431127031936 (-31527919978571496518311/7356250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_13 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3721296487225211121632854390835487243446517337033296260013900201992099654045506716190820587841616792671731202942606387506895722692929620649385908752521989917383728891423144577644856914070075575485381786165642034236592564382213002957103538561777920 (-63058762374201313770937/14712500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_14 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3720626560150157910940822021983719061187404260740692103478367191268316928480136595994693999440605470145473098046718812918659675550599023541768618171905179267691374556293653934219597264118076258780887758129001027007293750532620615997863284493209728 (-25218964413667795161/5885000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1000_15 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3721923697332803940890532569766739981178995797230131098705835161315502632435320519395463679568548839704902044957732660130108620177351898230120220232052501409065630023042538946912592197049358344188743067294860032032533032354058824537965508328046722 (-25227756876132968163/5885000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box1000 : ChartTree 93 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box1000_0)
            (.leaf leaf_relativeHlawka330Band0Box1000_1))
          (.leaf leaf_relativeHlawka330Band0Box1000_2))
        (.leaf leaf_relativeHlawka330Band0Box1000_3))
      (.leaf leaf_relativeHlawka330Band0Box1000_4))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box1000_5)
              (.leaf leaf_relativeHlawka330Band0Box1000_6))
            (.leaf leaf_relativeHlawka330Band0Box1000_7))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box1000_8)
            (.leaf leaf_relativeHlawka330Band0Box1000_9)))
        (.leaf leaf_relativeHlawka330Band0Box1000_10))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box1000_11)
            (.leaf leaf_relativeHlawka330Band0Box1000_12))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box1000_13)
            (.leaf leaf_relativeHlawka330Band0Box1000_14)))
        (.leaf leaf_relativeHlawka330Band0Box1000_15)))

private def supportIndex_relativeHlawka330Band0Box1000 {n : ℕ} (start : ℕ) (h : start+n≤93)
    (j : Fin n) : Fin 93 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box1000_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box1000.support (supportIndex_relativeHlawka330Band0Box1000 0 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box1000_through93 : ∀ j : Fin 29, ((model_relativeHlawka330Band0Box1000.support (supportIndex_relativeHlawka330Band0Box1000 64 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box1000 : ∀ j, ((model_relativeHlawka330Band0Box1000.support j).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box1000 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box1000_through64 a
    rwa [hEq] at hValid
  by_cases ht93 : j.val<93
  · let a : Fin 29 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box1000 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box1000_through93 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box1000_0_valid : leaf_relativeHlawka330Band0Box1000_0.Valid model_relativeHlawka330Band0Box1000 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box1000_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_1_valid : leaf_relativeHlawka330Band0Box1000_1.Valid model_relativeHlawka330Band0Box1000 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box1000_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_2_valid : leaf_relativeHlawka330Band0Box1000_2.Valid model_relativeHlawka330Band0Box1000 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box1000_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_3_valid : leaf_relativeHlawka330Band0Box1000_3.Valid model_relativeHlawka330Band0Box1000 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box1000_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_4_valid : leaf_relativeHlawka330Band0Box1000_4.Valid model_relativeHlawka330Band0Box1000 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box1000_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_5_valid : leaf_relativeHlawka330Band0Box1000_5.Valid model_relativeHlawka330Band0Box1000 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box1000_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_6_valid : leaf_relativeHlawka330Band0Box1000_6.Valid model_relativeHlawka330Band0Box1000 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box1000_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_7_valid : leaf_relativeHlawka330Band0Box1000_7.Valid model_relativeHlawka330Band0Box1000 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box1000_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_8_valid : leaf_relativeHlawka330Band0Box1000_8.Valid model_relativeHlawka330Band0Box1000 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box1000_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_9_valid : leaf_relativeHlawka330Band0Box1000_9.Valid model_relativeHlawka330Band0Box1000 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box1000_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_10_valid : leaf_relativeHlawka330Band0Box1000_10.Valid model_relativeHlawka330Band0Box1000 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box1000_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_11_valid : leaf_relativeHlawka330Band0Box1000_11.Valid model_relativeHlawka330Band0Box1000 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box1000_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_12_valid : leaf_relativeHlawka330Band0Box1000_12.Valid model_relativeHlawka330Band0Box1000 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box1000_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_13_valid : leaf_relativeHlawka330Band0Box1000_13.Valid model_relativeHlawka330Band0Box1000 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band0Box1000_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_14_valid : leaf_relativeHlawka330Band0Box1000_14.Valid model_relativeHlawka330Band0Box1000 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box1000_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1000_15_valid : leaf_relativeHlawka330Band0Box1000_15.Valid model_relativeHlawka330Band0Box1000 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box1000_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box1000 : tree_relativeHlawka330Band0Box1000.Valid model_relativeHlawka330Band0Box1000 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box1000_0_valid,leaf_relativeHlawka330Band0Box1000_1_valid⟩,leaf_relativeHlawka330Band0Box1000_2_valid⟩,leaf_relativeHlawka330Band0Box1000_3_valid⟩,leaf_relativeHlawka330Band0Box1000_4_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box1000_5_valid,leaf_relativeHlawka330Band0Box1000_6_valid⟩,leaf_relativeHlawka330Band0Box1000_7_valid⟩,⟨leaf_relativeHlawka330Band0Box1000_8_valid,leaf_relativeHlawka330Band0Box1000_9_valid⟩⟩,leaf_relativeHlawka330Band0Box1000_10_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box1000_11_valid,leaf_relativeHlawka330Band0Box1000_12_valid⟩,⟨leaf_relativeHlawka330Band0Box1000_13_valid,leaf_relativeHlawka330Band0Box1000_14_valid⟩⟩,leaf_relativeHlawka330Band0Box1000_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box1000 (p : ℝ) (hpa : (107/32 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (142957601/117700000 : ℝ) (516510831/235400000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box1000.orders model_relativeHlawka330Band0Box1000.signs := by
    simpa only [model_relativeHlawka330Band0Box1000,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box1000.orders model_relativeHlawka330Band0Box1000.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box1000.orders model_relativeHlawka330Band0Box1000.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box1000.caps j).Valid (107/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box1000_0_valid
    · exact cap_relativeHlawka330Band0Box1000_1_valid
    · exact cap_relativeHlawka330Band0Box1000_2_valid
    · exact cap_relativeHlawka330Band0Box1000_3_valid
    · exact cap_relativeHlawka330Band0Box1000_4_valid
    · exact cap_relativeHlawka330Band0Box1000_5_valid
    · exact cap_relativeHlawka330Band0Box1000_6_valid
    · exact cap_relativeHlawka330Band0Box1000_7_valid
    · exact cap_relativeHlawka330Band0Box1000_8_valid
  have hExtra : model_relativeHlawka330Band0Box1000.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box1000.extra.bound := by
    simp only [model_relativeHlawka330Band0Box1000,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box1000.signs i (model_relativeHlawka330Band0Box1000.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box1000 p (107/32 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridRelative67d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative67d20n128,support_relativeHlawka330Band0Box1000,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box1000 valid_relativeHlawka330Band0Box1000
private def model_relativeHlawka330Band0Box1001 : ChartReplay 128 115 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative67d20n128 (by decide) (67/47:ℚ) 8376817828905547330723955556677835776299333833232767359098094596185212012709218469983638253687178122669027291220508876169030524556909559033547220707498910359833487148907884413129986588861073252309297628492071388020691066576566932904247340297150330845428414521989241103803536359831005807053780888054597802319375348180650925108868155868366178645563418724571847007090201441381209892437423636807927322678064630917138809809272115478498168058142767689611035846042786938999881379291620204066441468211462624898949073614329493447048079172097365390283754906144939973138747806000762857280553111531514505931692774012034803100757501345927923244743204835107993137683133835261841849270416898944259994781102450284473395265862900721172701582874353619803493617878685221517886111715343090474265532737950860526772613341439273252509986962764297601205245644702509699029538962497697936842463056113060104813550044339922228107213534067537562608072389653478297071262071660258766001560411709478606721733726292122605483881622668294457693943955554094333132445269655588855864709329831268415759352098817937097205923929214689618006275422561897934770795724609977439817125921897335969436446111239271285207762563187283840211670316535930733569062940915861347021860644257541930540991512514204845877898384003977189053202926148878743626647588000597317406184908694390805182233062417620469830879674691992481106194134864848527362545556282743927920228657337677768258713233266425708581472929587812008101509860654809181729079204918650975309559766474255770341037697169220666276166232272575163199994903451458475956723933001912844980663285202911785616739695442801527104103853816067076863143034878024704815565688886331156065905847181833846799216775813335730332778955689913688482278133766570729299556324681258783869061337867312697659635191553789070574315693192116953778286510200034003087687386825587389426278539894716856929478178241512329380899705723484933215278082307441129999175772080464379715329655266356519441267895459016682184051319166425587706478340501938761139709091281267354443229773847226296527558665347468182366493148471945474151605149912473547171561390174333146873741403549161396848375063636633075381960547339473035723004467582616241196554699152849004697855512333457181294397636282186190939009534709758758927498462451785768375116174037261858311732910279443799496294719050740669523396460055164479613194174792304202485040837976207898672922745576908450489638624638266924601520078885365007569758890665008431849966344314905194989431444575297177162398894474352172997926850496782747771514279597086958241730450389359801818014502796714634996891309037394437803343700857000270117214732754295049354968892585140292970317203136696669140801187284288907603128690739813804440692111772038871096696114209925273968646014434946122945332111291592645698819614008943759584144850923805252659523540142030327474549146280942426366822357617802318278812876477999245856040740816733552701057695245584546484335544509740283549217648723095458011724540 j.val
  caps := ![cap_relativeHlawka330Band0Box1000_0,cap_relativeHlawka330Band0Box1000_2,cap_relativeHlawka330Band0Box1000_3,cap_relativeHlawka330Band0Box1000_4,cap_relativeHlawka330Band0Box1000_8,cap_relativeHlawka330Band0Box1000_5,cap_relativeHlawka330Band0Box1000_6,cap_relativeHlawka330Band0Box1000_1,cap_relativeHlawka330Band0Box1000_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box1001_0 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3720785863182468231077635818850891610149099990479689926132524340085303247784379851572966175157970689316877712675238379237047803100488061632975404939799634658770921517392405860422563268894779010179275605765880243950649490018159272776114725452153088 (-315250557091945396131553/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_1 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3720785550619291689866091340009930345951832980928407449905309423060026453423205108212945820861699785728972947371914608147277188241966411693770156516010040500242961335562531677996549368621992717038220444555555940667407857437096352385810899021496576 (-31525052566609969302593/7356250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_2 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3722418927639101804902675854450854473335929731589939428443945816009457677570720789002823219483303926662578133778955201757378082730464838226744441910421845234973488128245451225487602247280551318763484298741063810934949148516495950493966102226555008 (-31538891813742093218843/7356250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_3 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3722585393577541525122515276090591919512100642723412643175399884232010608749678532340226918272936294343937564305023796872171325575053481263287634695093237133720051903942841955411728457078031569778972152528109596533772551987868132637001703393493248 (-50464484089129306329/11770000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_4 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3722388609010977351213923554493537916734644500098853297368316058806019297343422849200092940797410304369889996087023769392923685880435230193907948410349626143626300165091398049386643067894665584331721028406208551215693285694796179554613042109382913 (-315386346279508647763127/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_5 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3722445000617411658061743576481661450761832194705256849052447669588389271455814536073945364035878166325253252541126047523475491687819691119249082508586441855212225447027042399421436941699003275826297064652329193285665383217607246725275146988716290 (-4927986479345393550591/1149414062500000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_6 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3722389624841300980251708400869267566657236948717409635007566771334682722799610790612567022072507158594528349407408183117037757507913751730634407593243353450894789712644995767352981240900570988675749467403267572869761982808615684646821690035568898 (-31538643495375891750093/7356250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_7 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3721294742080808993525763654251266485236875453046100081112230864341441152599030972798906221857446147342025118533367855030087867517594118659936567337927224149322063039637908934502486933041429889237584609098624097909758490550958034253041438665638144 (-315293669688013076281553/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_8 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3721181646304763617109675131514414813030609735911689308308073628034564066886806654002007775497613890091818347780896777900820880962130748799324017627926561845666481341118243890914038797204992138223131733276940601493233044947556973340647773677453569 (-78821021781904273398753/18390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_9 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3721348398759448523523777785484857874551003829187153626439552830011998449427645726384441913365651985274096758576762620527615198975253347061955799705896254260660546020776833179043912184964136763664235017135127246736307479514768560482152597816770816 (-78824553687140660191953/18390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_10 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3721357150528391414142160249692181967551701185996536893475441862330614934416554854527203165030828693783217280740702186841726640131564117444895763719555997760278740183702273392299880408679943396951753902880577194871704265553082170469943993224823041 (-63059790822601566801309/14712500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_11 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3720588948381247026832810621768241244107250992069958591252701512568432880436586242914191962976493587523960490646208450722154012326400796527264402010783177523897225636970619468872322351955136392534488843518873361668642247288775957083306411471380610 (-39404233550826862717893/9195312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_12 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3721976129805669048927454594829757889126695294889454429095799304084435115727365990812250989447250064075018550588573638961349853835275628911366016629395012926810766031644363211564457448365916875802709218815438660758408040374449491504249187374366982 (-315351399091526435556877/73562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_13 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3720338168525935894940406902363247052385388723846458051196725093888604161164396377631172064786284241217946208715801533851602258371253399825728026778278838010700072365648914381485366032555894898649494943904916696551597249473589043404451418628063490 (-31521262168589122198311/7356250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_14 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3721300159842535558956325050809006999588155871181562121494873034494144786885761554188309474866950595356025181216705108952129918164196382067260642034044147786329436412028364284970390341074578855898311732006857374298500919775750070411728147504857346 (-78823532114526611805003/18390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box1001_15 : ReplayLeaf 115 9 := (decodeReplayLeaf 16 3718264207661858885420783124494831688031290974774833758944093320348878543096333256102993383296846740498040431640337403944418631751019408197552991574158202339915904967242826847255971847614087834579759564785201149359744477332842948520990015122632834 (-7875922428045527907859/1839062500000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box1001 : ChartTree 115 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box1001_0)
              (.leaf leaf_relativeHlawka330Band0Box1001_1))
            (.leaf leaf_relativeHlawka330Band0Box1001_2))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box1001_3)
            (.leaf leaf_relativeHlawka330Band0Box1001_4)))
        (.split 2 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box1001_5)
            (.leaf leaf_relativeHlawka330Band0Box1001_6))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box1001_7)
              (.leaf leaf_relativeHlawka330Band0Box1001_8))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box1001_9)
              (.leaf leaf_relativeHlawka330Band0Box1001_10)))))
      (.leaf leaf_relativeHlawka330Band0Box1001_11))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box1001_12)
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box1001_13)
          (.leaf leaf_relativeHlawka330Band0Box1001_14))
        (.leaf leaf_relativeHlawka330Band0Box1001_15)))

private def supportIndex_relativeHlawka330Band0Box1001 {n : ℕ} (start : ℕ) (h : start+n≤115)
    (j : Fin n) : Fin 115 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box1001_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box1001.support (supportIndex_relativeHlawka330Band0Box1001 0 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box1001_through115 : ∀ j : Fin 51, ((model_relativeHlawka330Band0Box1001.support (supportIndex_relativeHlawka330Band0Box1001 64 (by decide) j)).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box1001 : ∀ j, ((model_relativeHlawka330Band0Box1001.support j).witness).Valid supportGridRelative67d20n128 (67/47:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box1001 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box1001_through64 a
    rwa [hEq] at hValid
  by_cases ht115 : j.val<115
  · let a : Fin 51 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box1001 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box1001_through115 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box1001_0_valid : leaf_relativeHlawka330Band0Box1001_0.Valid model_relativeHlawka330Band0Box1001 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box1001_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_1_valid : leaf_relativeHlawka330Band0Box1001_1.Valid model_relativeHlawka330Band0Box1001 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box1001_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_2_valid : leaf_relativeHlawka330Band0Box1001_2.Valid model_relativeHlawka330Band0Box1001 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box1001_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_3_valid : leaf_relativeHlawka330Band0Box1001_3.Valid model_relativeHlawka330Band0Box1001 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box1001_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_4_valid : leaf_relativeHlawka330Band0Box1001_4.Valid model_relativeHlawka330Band0Box1001 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box1001_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_5_valid : leaf_relativeHlawka330Band0Box1001_5.Valid model_relativeHlawka330Band0Box1001 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box1001_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_6_valid : leaf_relativeHlawka330Band0Box1001_6.Valid model_relativeHlawka330Band0Box1001 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box1001_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_7_valid : leaf_relativeHlawka330Band0Box1001_7.Valid model_relativeHlawka330Band0Box1001 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box1001_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_8_valid : leaf_relativeHlawka330Band0Box1001_8.Valid model_relativeHlawka330Band0Box1001 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box1001_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_9_valid : leaf_relativeHlawka330Band0Box1001_9.Valid model_relativeHlawka330Band0Box1001 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box1001_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_10_valid : leaf_relativeHlawka330Band0Box1001_10.Valid model_relativeHlawka330Band0Box1001 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box1001_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_11_valid : leaf_relativeHlawka330Band0Box1001_11.Valid model_relativeHlawka330Band0Box1001 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box1001_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_12_valid : leaf_relativeHlawka330Band0Box1001_12.Valid model_relativeHlawka330Band0Box1001 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box1001_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_13_valid : leaf_relativeHlawka330Band0Box1001_13.Valid model_relativeHlawka330Band0Box1001 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box1001_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_14_valid : leaf_relativeHlawka330Band0Box1001_14.Valid model_relativeHlawka330Band0Box1001 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box1001_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box1001_15_valid : leaf_relativeHlawka330Band0Box1001_15.Valid model_relativeHlawka330Band0Box1001 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box1001) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box1001_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box1001 : tree_relativeHlawka330Band0Box1001.Valid model_relativeHlawka330Band0Box1001 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box1001_0_valid,leaf_relativeHlawka330Band0Box1001_1_valid⟩,leaf_relativeHlawka330Band0Box1001_2_valid⟩,⟨leaf_relativeHlawka330Band0Box1001_3_valid,leaf_relativeHlawka330Band0Box1001_4_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box1001_5_valid,leaf_relativeHlawka330Band0Box1001_6_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box1001_7_valid,leaf_relativeHlawka330Band0Box1001_8_valid⟩,⟨leaf_relativeHlawka330Band0Box1001_9_valid,leaf_relativeHlawka330Band0Box1001_10_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box1001_11_valid⟩,⟨leaf_relativeHlawka330Band0Box1001_12_valid,⟨⟨leaf_relativeHlawka330Band0Box1001_13_valid,leaf_relativeHlawka330Band0Box1001_14_valid⟩,leaf_relativeHlawka330Band0Box1001_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box1001 (p : ℝ) (hpa : (107/32 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (142957601/117700000 : ℝ) (516510831/235400000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box1001.orders model_relativeHlawka330Band0Box1001.signs := by
    simpa only [model_relativeHlawka330Band0Box1001,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box1001.orders model_relativeHlawka330Band0Box1001.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box1001.orders model_relativeHlawka330Band0Box1001.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box1001.caps j).Valid (107/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box1000_0_valid
    · exact cap_relativeHlawka330Band0Box1000_2_valid
    · exact cap_relativeHlawka330Band0Box1000_3_valid
    · exact cap_relativeHlawka330Band0Box1000_4_valid
    · exact cap_relativeHlawka330Band0Box1000_8_valid
    · exact cap_relativeHlawka330Band0Box1000_5_valid
    · exact cap_relativeHlawka330Band0Box1000_6_valid
    · exact cap_relativeHlawka330Band0Box1000_1_valid
    · exact cap_relativeHlawka330Band0Box1000_7_valid
  have hExtra : model_relativeHlawka330Band0Box1001.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box1001.extra.bound := by
    simp only [model_relativeHlawka330Band0Box1001,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box1001.signs i (model_relativeHlawka330Band0Box1001.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box1001 p (107/32 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridRelative67d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative67d20n128,support_relativeHlawka330Band0Box1001,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box1001 valid_relativeHlawka330Band0Box1001
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (107/32 : ℝ)≤p) (hb : p≤(67/20 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (142957601/117700000 : ℝ) (516510831/235400000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box1000 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box1001 p ha hb X h he ht

#print axioms solution
