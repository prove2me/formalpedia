-- Prove2me | solution 1 for Hlawka330.b0r18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:55:13.384133+00:00
-- url     : https://prove2.me/submissions/48593715-ff94-47a7-9eeb-8f6b213deb64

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

def gridExponentsRelative529d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112189762266, 10112189762269), (10224757262504, 10224757262507), (10337700852169, 10337700852172),
  (10451018902463, 10451018902466), (10564709803949, 10564709803952), (10678771966177, 10678771966180), (10793203817318, 10793203817321),
  (10908003803812, 10908003803815), (11023170390020, 11023170390023), (11138702057891, 11138702057894), (11254597306630, 11254597306633),
  (11370854652384, 11370854652387), (11487472627927, 11487472627930), (11604449782358, 11604449782361), (11721784680806, 11721784680809),
  (11839475904142, 11839475904145), (11957522048697, 11957522048700), (12075921725989, 12075921725992), (12194673562455, 12194673562458),
  (12313776199190, 12313776199193), (12433228291694, 12433228291697), (12553028509620, 12553028509623), (12673175536536, 12673175536539),
  (12793668069685, 12793668069688), (12914504819754, 12914504819757), (13035684510651, 13035684510654), (13157205879280, 13157205879283),
  (13279067675328, 13279067675331), (13401268661056, 13401268661059), (13523807611089, 13523807611092), (13646683312218, 13646683312221),
  (13769894563204, 13769894563207), (13893440174583, 13893440174586), (14017318968478, 14017318968481), (14141529778418, 14141529778421),
  (14266071449158, 14266071449161), (14390942836500, 14390942836503), (14516142807122, 14516142807125), (14641670238412, 14641670238415),
  (14767524018301, 14767524018304), (14893703045103, 14893703045106), (15020206227355, 15020206227358), (15147032483664, 15147032483667),
  (15274180742558, 15274180742561), (15401649942331, 15401649942334), (15529439030906, 15529439030909), (15657546965688, 15657546965691),
  (15785972713425, 15785972713428), (15914715250073, 15914715250076), (16043773560661, 16043773560664), (16173146639163, 16173146639166),
  (16302833488366, 16302833488369), (16432833119743, 16432833119746), (16563144553337, 16563144553340), (16693766817632, 16693766817635),
  (16824698949439, 16824698949442), (16955939993777, 16955939993780), (17087489003762, 17087489003765), (17219345040494, 17219345040497),
  (17351507172945, 17351507172948), (17483974477854, 17483974477857), (17616746039622, 17616746039625), (17749820950205, 17749820950208),
  (17883198309017, 17883198309020), (18016877222825, 18016877222828), (18150856805655, 18150856805658), (18285136178695, 18285136178698),
  (18419714470200, 18419714470203), (18554590815399, 18554590815402), (18689764356406, 18689764356409), (18825234242128, 18825234242131),
  (18960999628179, 18960999628182), (19097059676794, 19097059676797), (19233413556744, 19233413556747), (19370060443252, 19370060443255),
  (19506999517911, 19506999517914), (19644229968607, 19644229968610), (19781750989438, 19781750989441), (19919561780635, 19919561780638),
  (20057661548487, 20057661548490), (20196049505268, 20196049505271), (20334724869162, 20334724869165), (20473686864190, 20473686864193),
  (20612934720140, 20612934720143), (20752467672496, 20752467672499), (20892284962371, 20892284962374), (21032385836437, 21032385836440),
  (21172769546862, 21172769546865), (21313435351242, 21313435351245), (21454382512536, 21454382512539), (21595610299005, 21595610299008),
  (21737117984151, 21737117984154), (21878904846650, 21878904846653), (22020970170300, 22020970170303), (22163313243953, 22163313243956),
  (22305933361464, 22305933361467), (22448829821630, 22448829821633), (22592001928135, 22592001928138), (22735448989493, 22735448989496),
  (22879170318994, 22879170318997), (23023165234651, 23023165234654), (23167433059145, 23167433059148), (23311973119778, 23311973119781),
  (23456784748413, 23456784748416), (23601867281431, 23601867281434), (23747220059678, 23747220059681), (23892842428416, 23892842428419),
  (24038733737277, 24038733737280), (24184893340212, 24184893340215), (24331320595446, 24331320595449), (24478014865433, 24478014865436),
  (24624975516807, 24624975516810), (24772201920341, 24772201920344), (24919693450902, 24919693450905), (25067449487406, 25067449487409),
  (25215469412776, 25215469412779), (25363752613901, 25363752613904), (25512298481593, 25512298481596), (25661106410545, 25661106410548),
  (25810175799295, 25810175799298), (25959506050180, 25959506050183), (26109096569302, 26109096569305), (26258946766487, 26258946766490),
  (26409056055248, 26409056055251), (26559423852745, 26559423852748), (26710049579752, 26710049579755), (26860932660615, 26860932660618),
  (27012072523221, 27012072523224)
]

def supportGridRelative529d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative529d160n128[i.val]!⟩

theorem supportGridValidRelative529d160n128 : supportGridRelative529d160n128.Valid (529/369:ℚ) (529/369:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1057/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1167439716009/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1610984160781/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6167439716009/5000000000000 : ℝ) ^ (1057/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6167439716009/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1057/320:ℚ)) ⟨6167439716009, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13945863592799/10000000000000 : ℝ) ^ (1057/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13945863592799/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1057/320:ℚ)) ⟨13945863592799, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1057/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1395528451/1162700000:ℚ),(5167787181/2325400000:ℚ),(22401/31250:ℚ),(1167439716009/5000000000000:ℚ),(1610984160781/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0180_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002313/10000000000000:ℚ),(51029/100000000:ℚ),(251761/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0180_0_valid : cap_relativeHlawka330Band0Box0180_0.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0180_0) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(1053516113/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1053516113/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0180_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000213/10000000000000:ℚ),(251761/100000000:ℚ),(251761/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0180_1_valid : cap_relativeHlawka330Band0Box0180_1.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0180_1) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1299843/1250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0180_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997490852313/10000000000000:ℚ),(452493/100000000:ℚ),(251743/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0180_2_valid : cap_relativeHlawka330Band0Box0180_2.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0180_2) (p:=(1057/320:ℚ)) (caps:=![⟨(1053516113/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1053516113/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1299843/1250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0180_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9975330687713/10000000000000:ℚ),(1112653/50000000:ℚ),(251579/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0180_3_valid : cap_relativeHlawka330Band0Box0180_3.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0180_3) (p:=(1057/320:ℚ)) (caps:=![⟨(1299843/1250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1299843/1250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0180_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000009947/10000000000000:ℚ),(1238533/100000000:ℚ),(251761/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0180_4_valid : cap_relativeHlawka330Band0Box0180_4.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0180_4) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1299843/1250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0180_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975330687713/10000000000000:ℚ),(1237641/100000000:ℚ),(1112653/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0180_5_valid : cap_relativeHlawka330Band0Box0180_5.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0180_5) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(25660233253/2500000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(25660233253/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0180_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000009947/10000000000000:ℚ),(251761/100000000:ℚ),(1238533/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0180_6_valid : cap_relativeHlawka330Band0Box0180_6.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0180_6) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(25660233253/2500000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(25660233253/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0180_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9975330687713/10000000000000:ℚ),(1112653/50000000:ℚ),(1237641/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0180_7_valid : cap_relativeHlawka330Band0Box0180_7.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0180_7) (p:=(1057/320:ℚ)) (caps:=![⟨(1299843/1250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(25660233253/2500000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(25660233253/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0180_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000009947/10000000000000:ℚ),(1238533/100000000:ℚ),(1238533/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0180_8_valid : cap_relativeHlawka330Band0Box0180_8.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0180_8) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(25660233253/2500000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(25660233253/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0180 : ChartReplay 128 67 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative529d160n128 (by decide) (529/369:ℚ) 897482600103258485731999040567578191116961746415959831889731546038474410868588313877905881156856019253369493886311620598827746554850080493150543006699055451217756808030462739099735981623643495671409844598947431739170733233098855184911846277853514516967818488730204023477463114625957526135283992847015957319562602236441199424108323878468902546862187547350581260868242079964539176624524815995227952413560804017638622050233156665176789554472424947408671389974326679639176481704377223844308569455851430715355634670936560477410643655751637988569241693595761954811032219336753411140883318849192976991554809972972399553440087002037972117967572476447024252117749750157278657006329437878946504449677394720886650293039683702455199180209128593178127697625151193352681982356637338184412009749452555088719909603155477116296821233584016518932170261590471733656873897103260867521191039321958592840299791108702253074622630277093739968056176126097304652245249116117035396142284273427320332641951873115059060525038003636533041519836369639956629106900848685709611455726338242165776263512871066539252239806465866958462597315134025647524676978976262034341630423906700100174883742625969147620418662430346875706903128773630879983174422639832330803239565613791125139761067382833012973236816566269137959613496309871873131823129901276335058399769074664570966232687691994936750259383638261704959455144396601340160052102688056094058759866816118986041680328474610252356924057890526186711871959327888882007766547798451313972393706069260201632228096323020200856871320270999983752604285920013595157992840748758895873460116312530168815497660446726406604804878568392582114015922746705488251586444359824487079129300011889786788416058043526181263563267880861210840912192 j.val
  caps := ![cap_relativeHlawka330Band0Box0180_0,cap_relativeHlawka330Band0Box0180_1,cap_relativeHlawka330Band0Box0180_2,cap_relativeHlawka330Band0Box0180_3,cap_relativeHlawka330Band0Box0180_4,cap_relativeHlawka330Band0Box0180_5,cap_relativeHlawka330Band0Box0180_6,cap_relativeHlawka330Band0Box0180_7,cap_relativeHlawka330Band0Box0180_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0180_0 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3647757560738116665432662148820738388099850189032043490396359623003551465875007779136935575256458549121530928012899017936772322052568692411245483014023190746945542122761292783600741278037900431181279180774734077073707357421397438058369172278272129 (-24424649818949441750014731/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0180_1 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3647557832868306829968112715247078079251838788084117815880532240175233316340082116551483703092074164423151734953469633728789225019351679301641432543000552359589984100237959894453036005725087119964851368603066775258059393995001685724410332675215618 (-12211656200484060058301727/2906750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0180_2 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3647825308806632207369494523937131676268287119653811405640805094194891759541650478010529810222645233882019312511338973062589310008176194328240460567438067869993686023630452189898141862243907346023400539615642890583130192359587727370272941735317762 (-24425103201312040230845631/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0180_3 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3644689857348089925144982428476268218607188049839609902771785269592479544621738434457974925933542762761417009572407413967274836687292739149201179175194408464812086695783149009086015100141722477526372794923726861017478704488232548893477682830807297 (-24404108868502493733221331/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0180_4 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3647730029131649678860647566993488221395728115586759215174830940375830235228919225830442440541700540916678624460209484170542131203199692688874607806345518899783947042605981588974724831872476298783519419039287849489403122502198162981922481250406657 (-24424465348255452210727863/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0180_5 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3647855236730786423789237644052353317586162134878733993314940024608119553396108695990170917342845033430153695179355198224313197755999964663516185540186235600182992647831357413450454599528161093799407694475962460442043209670518026490888394452971648 (-24425303855729485634051223/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0180_6 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3647851980864363459207135531585124302873714959097823023812736430020664710486530278297366851622024611078429168311550173029438030625108637313731869025270045245091917670312247634838086941448791408068251453117985933817078003482265898575616552800784644 (-1221264106564133591665707/290675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0180_7 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3646680337797099125770621540509173658911613625635867073168978557056802236232826474491443737699780399826998629252185637143106811979838123456075106519704095408799962285462693160550518316276148823735734071976123092445655094177752059567828214058528898 (-12208718376173952676830027/2906750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0180_8 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3645219704026190028169004341512593012239201964075597923304895536122545917831213588081561034982553991588617138762209695821873202327789382900733277626262324833482810314354490925085066354215295474809673537055027539142068252643224207524369044459069570 (-24407656935397692482715363/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0180_9 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3644968455326114183374838982853118529404153435710703420899586498118136074987805122968832026284547636393626578526375548313690932269739025280925360371973497859307649796971139607220283573601659409187638422308027927305990697487911394697421650365198466 (-1220298713270241170425707/290675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0180_10 : ReplayLeaf 67 9 := (decodeReplayLeaf 16 3646064327869998781243585589639809614258436863912406715352581502694016792346325635395884525968703200691663022921312972370004548387874910623792875728397205885454787166028575132284025322882626440042757143405398841297076341906591142229982840762568968 (-24413312550593669578184637/5813500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0180 : ChartTree 67 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band0Box0180_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0180_1)
                  (.leaf leaf_relativeHlawka330Band0Box0180_2)))
              (.leaf leaf_relativeHlawka330Band0Box0180_3))
            (.leaf leaf_relativeHlawka330Band0Box0180_4))
          (.leaf leaf_relativeHlawka330Band0Box0180_5))
        (.leaf leaf_relativeHlawka330Band0Box0180_6))
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0180_7)
          (.leaf leaf_relativeHlawka330Band0Box0180_8))
        (.leaf leaf_relativeHlawka330Band0Box0180_9)))
    (.leaf leaf_relativeHlawka330Band0Box0180_10)

private def supportIndex_relativeHlawka330Band0Box0180 {n : ℕ} (start : ℕ) (h : start+n≤67)
    (j : Fin n) : Fin 67 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0180_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0180.support (supportIndex_relativeHlawka330Band0Box0180 0 (by decide) j)).witness).Valid supportGridRelative529d160n128 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0180_through67 : ∀ j : Fin 3, ((model_relativeHlawka330Band0Box0180.support (supportIndex_relativeHlawka330Band0Box0180 64 (by decide) j)).witness).Valid supportGridRelative529d160n128 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0180 : ∀ j, ((model_relativeHlawka330Band0Box0180.support j).witness).Valid supportGridRelative529d160n128 (529/369:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0180 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0180_through64 a
    rwa [hEq] at hValid
  by_cases ht67 : j.val<67
  · let a : Fin 3 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0180 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0180_through67 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0180_0_valid : leaf_relativeHlawka330Band0Box0180_0.Valid model_relativeHlawka330Band0Box0180 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0180) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0180_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0180_1_valid : leaf_relativeHlawka330Band0Box0180_1.Valid model_relativeHlawka330Band0Box0180 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0180) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0180_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0180_2_valid : leaf_relativeHlawka330Band0Box0180_2.Valid model_relativeHlawka330Band0Box0180 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0180) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0180_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0180_3_valid : leaf_relativeHlawka330Band0Box0180_3.Valid model_relativeHlawka330Band0Box0180 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0180) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0180_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0180_4_valid : leaf_relativeHlawka330Band0Box0180_4.Valid model_relativeHlawka330Band0Box0180 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0180) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0180_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0180_5_valid : leaf_relativeHlawka330Band0Box0180_5.Valid model_relativeHlawka330Band0Box0180 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0180) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0180_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0180_6_valid : leaf_relativeHlawka330Band0Box0180_6.Valid model_relativeHlawka330Band0Box0180 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0180) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0180_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0180_7_valid : leaf_relativeHlawka330Band0Box0180_7.Valid model_relativeHlawka330Band0Box0180 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0180) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0180_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0180_8_valid : leaf_relativeHlawka330Band0Box0180_8.Valid model_relativeHlawka330Band0Box0180 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0180) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0180_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0180_9_valid : leaf_relativeHlawka330Band0Box0180_9.Valid model_relativeHlawka330Band0Box0180 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0180) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0180_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0180_10_valid : leaf_relativeHlawka330Band0Box0180_10.Valid model_relativeHlawka330Band0Box0180 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0180) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band0Box0180_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0180 : tree_relativeHlawka330Band0Box0180.Valid model_relativeHlawka330Band0Box0180 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0180_0_valid,⟨leaf_relativeHlawka330Band0Box0180_1_valid,leaf_relativeHlawka330Band0Box0180_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0180_3_valid⟩,leaf_relativeHlawka330Band0Box0180_4_valid⟩,leaf_relativeHlawka330Band0Box0180_5_valid⟩,leaf_relativeHlawka330Band0Box0180_6_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0180_7_valid,leaf_relativeHlawka330Band0Box0180_8_valid⟩,leaf_relativeHlawka330Band0Box0180_9_valid⟩⟩,leaf_relativeHlawka330Band0Box0180_10_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0180 (p : ℝ) (hpa : (1057/320 : ℝ)≤p) (hpb : p≤(529/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1395528451/1162700000 : ℝ) (5167787181/2325400000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0180.orders model_relativeHlawka330Band0Box0180.signs := by
    simpa only [model_relativeHlawka330Band0Box0180,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0180.orders model_relativeHlawka330Band0Box0180.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0180.orders model_relativeHlawka330Band0Box0180.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0180.caps j).Valid (1057/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0180_0_valid
    · exact cap_relativeHlawka330Band0Box0180_1_valid
    · exact cap_relativeHlawka330Band0Box0180_2_valid
    · exact cap_relativeHlawka330Band0Box0180_3_valid
    · exact cap_relativeHlawka330Band0Box0180_4_valid
    · exact cap_relativeHlawka330Band0Box0180_5_valid
    · exact cap_relativeHlawka330Band0Box0180_6_valid
    · exact cap_relativeHlawka330Band0Box0180_7_valid
    · exact cap_relativeHlawka330Band0Box0180_8_valid
  have hExtra : model_relativeHlawka330Band0Box0180.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0180.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0180,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0180.signs i (model_relativeHlawka330Band0Box0180.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0180 p (1057/320 : ℝ) (529/160:ℚ) (529/369:ℚ) supportGridRelative529d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative529d160n128,support_relativeHlawka330Band0Box0180,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0180 valid_relativeHlawka330Band0Box0180
private def cap_relativeHlawka330Band0Box0181_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997490852313/10000000000000:ℚ),(452493/100000000:ℚ),(25513/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0181_3_valid : cap_relativeHlawka330Band0Box0181_3.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0181_3) (p:=(1057/320:ℚ)) (caps:=![⟨(1053516113/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1053516113/10000000000000:ℚ),(1053516113/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1053516113/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0181_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1998996421799/2000000000000:ℚ),(452459/100000000:ℚ),(452459/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0181_4_valid : cap_relativeHlawka330Band0Box0181_4.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0181_4) (p:=(1057/320:ℚ)) (caps:=![⟨(1053516113/10000000000000:ℚ),(1053516113/10000000000000:ℚ)⟩,⟨(1053516113/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1053516113/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1299843/1250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0181 : ChartReplay 128 174 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative529d160n128 (by decide) (529/369:ℚ) 23513328742812111810609290863791451761771522039982483276252122437265073814402990660069920222137180910999257068229109767143660845655923308125738775533358793354032096058289477994621936595679947649399635304285819371587936282087291631996449779273730067462326817173016399883910030038379427342797144368694560393053780753605366338680560751006472951636760184555084493145850702072903668959463229442959579083351696080011870148730401679962698645954864719335081110983315538631175583032750672055993530462450939299908049678097195396574961618714597467117839076368586879777973095238784096081975735555910389826068135524038334654102817575075983425679703850371867536977754579740990956028027468439840067240082652443448353816817741385787136354787267045663544188218335991215067182751418838938367795492755718662786282659218222706135456965627562841828388617119320390490332984578092389772057265531306044605504196468739245857058995110537442845130366239409054215350068042564379969637980726666940300976925523140067514657062781934868269403052225387648636618528950857274445391233239389677705934165188892515015957147202989375152376505796626724353129185690407121863333622282368161884838869901957461337466995664415807590570080601693790321582107776944890334147660803425795256676213577682349422263954043536527303188315469730796130494046624024888198376562933054959517220280438577634520463797543270645349549306026401214428993828023819755068740795350824015738048086235928481114174239366976477828837054021408427491939117495109439527955104299446436767004862585727790597860580733823036914522858773566484064638465259114393629503363050918895642126437903632196386860627564244162179105723036382020120772936189735983449576045370655770687191136824804188065302560233732949278347027101469723878702455232859502211652274669654765804762078766240419539247418582514660119843402809112676723834408465447685678365550030637773730460727781251493457547802850141737940925076955101403992373182230192473846721147534665214007008603463529700248459703538409429538981930770426238749187130119867626432286560621650341874402426802431096944524973292158262613005174398541289901852204873850590480720744106705681269362354213865058130010310211043290645840592027946151217943445019643573584766583412665083277701641275976982679871374538299131644642475068431494469222319421701036228192000203567245377085884759280323336942404328632465371967494203381959068821897520266686787120382567052556731346142877302910781667795574946353942233317489393481329993015739549578849882140707344569523386514232813786805613044152307700006712772357585131618732785504131175194362279314787580079916121485512984836165637068078529023777895806233229953509715344919612207391750810738410001021322009024850522166740950783269171639917190279314889312859449793137428810338502528074784006191335018005010345247557353545519799653868615850399954377016594689630079462114185367279429260475576866233570790587644515725616247414849650024343202410490423094157014271765681121021673865017652127151760307981120324896409041599252190351049260649759233969026143424773070290315246942467266242330792184229618647006832231731405528615420441323993202442461360485419707065391370018704362768634344363914585298486859890153614290249315609048247950141462881506853633412878246997685649395234719627339300885822816271221496722629525678879390843407034890484837148516197684371682707236911110111461476422290096344283232500336977830976827775455264999509190063519046235042842499135048548012066839622318876997867632596477020107414852651068420031851566878331894281736891228381410853663942208605614712694257250236123470488925620377914580967678424271939172974587635195017541052912672504382134877046547249197016227732635039370218198976202779412131549800645426526693844520086167707623127230692058397441875431435976976564038776546885639131854891258023628094614767640188510382437457513726481660682704137236325800284107032294438331071250985290939201786748192694958676668341732951637908750012847063744484889884961862497098918474994708701964526444022906544734828156075757893082174934454240971160883341175318731364706308332801440068535502291540801062396931201508477463608134438290453433385997547712999481175651714935709962464108965702075217404248182527431815764411685575788420294348198096875991908887527107993567333197388590755573189755372005294447417883013477763365042767316260643427335573918116112185072447066608338866512972345716836205912757018505981162317413379130351194701926628716389945399944266862996026852511323014184897192453747339007442346604719963094508 j.val
  caps := ![cap_relativeHlawka330Band0Box0180_1,cap_relativeHlawka330Band0Box0180_0,cap_relativeHlawka330Band0Box0180_2,cap_relativeHlawka330Band0Box0181_3,cap_relativeHlawka330Band0Box0181_4,cap_relativeHlawka330Band0Box0180_3,cap_relativeHlawka330Band0Box0180_4,cap_relativeHlawka330Band0Box0180_5,cap_relativeHlawka330Band0Box0180_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0181_0 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647854246947393500097327935874630605721323141659666378456403450062225235154657553656765733857541336580074283443639874585479950328405942329858769471513176969702770211519621328370912252375395830773733014708285638936103411067298785986669916239859968 (-24425297288093737986492177/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_1 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647741958626221280238469467794881307890186340291727987900682631415808000410780204114336981316552850703996590913651581583594540745999030071888522768917059569014902860546286055313101768155520408773427063705487982576810598644219765750050223681343744 (-24424545309343247229695631/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_2 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647765583192981408602016078929213738577101278945559888112399880697658811149236157088771636644147844537220174913784913104381330651285915708473720424793798950512668068403117007202362261075713852924557833056762658285749904377809288115244165820592257 (-12212351824612755958617177/2906750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_3 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647857633048472806946904103542285780378455987570985191512386347060405006828631528008050382273907181282507662301090591750443167018349494113983466056838187286163157034550273196319315425714062962996840838274673245089007578125102220563959899963912323 (-24425320273852883327376531/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_4 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647812858373433089473313117187847382284379286643515577965690545294790778775328973911182522856526015053008758960608364239846735879148480462720857597081278719327595564549216564926088843584695972968503617063772855799378060387893664522370507361652996 (-24425019932568919514231709/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_5 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647827809312044640462809361099487362893129254953145864418972420373863425497474544724989080027184900474503154530326586507946339087521390556349483967443348754117298989491743859276075158943008161700193536575899252900038074440004782211690469971104004 (-24425120183064671120686887/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_6 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647830075395074245261997343072237200698874529359726616883700534078077241516704496529965582978319464822791486566105534950171738727651281296107957562766771452540121206088776209130236654577021404132739862991635988118131233209977360248924476550320388 (-24425135743742033724136887/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_7 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647832627994349280479521507832335601753579584167495195120410861857271863106538797752664847328433829733601024920719610167440390215148772386839551012224088476403948384085626464760118714025712892646874035501427746148340709298334057283278144824840452 (-4885030486193530903389471/1162700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_8 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3646474593086140805395135257156732883910502489587994669727921103502480658337957061088249375098967332481550242951925015893904783771337222062140915715957310815548272593686157750204854402672854194804859134038493049578124616844130526655205839903559936 (-24416059447308380935602231/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_9 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647861383806591253694329251915261468319009967048117143489626786204367982071375898218283975137437521307606350851895579260976782291347530876136020639804190811370949207282315099867494576172564804009233574819303527967186590838635033761755770968248576 (-24425345251175248656648777/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_10 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3646510928555413752740084145051476190146559851622552589026209001539614978019194369351068777291071679102604832177609019785827791180994239914442481319113718415442737095952361728144812796969027617841271534601189724488336866234853870402067311067304192 (-24416302421375945063502231/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_11 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647370581478627970951399026160414975545679988472138270550556142995139552232889675719037265507635824957353823448825947029580086509705406313148224536693076943030422841348643231670937165731998674620785601869545232702659869325381872653474634191134849 (-24422058964691026953733131/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_12 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647735004095543467526944473628612230046564784048651121131732691368134019124132674017684539677035783968203604937040208238163444831415400836781823439498609956184187860672836140036612886213529342913748364016769682909435509990572250141010342993367298 (-24424498593757340920183131/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_13 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647717604745382557018105817075045618012330556778593156052442745369227167477804393271899354488739861442107020626718609857320573214697267279760697723120345118520934723980747555361896308119615055481719848460418544581407873936448115142271114289254656 (-24424381920665194666008831/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_14 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3646881081497232303821867835223930256000610526156956955340272479319533854005953914896127407551136485351100340526150408903131714337893182353664082247306309355005043388490992111619889361359616670006166769802221692268309069388337424421498273325506688 (-24418781138844030548921331/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_15 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3646275464295752199500732978398457091895596908850997020173528938443611303893751268259157854056070261174177750079287755469574508726455513969833935187830798327777024254985937725304881019898199386005559302581380353706601804688185254810116076667351168 (-24414725983830488774186277/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_16 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647846745431156379546958206476716463717236169002180287366477564676817372386314468204154396194245862121016444678375386260589238646203196415935686367250043744703310297520601369388846931979264608492561618210690405773731186661723798839663993887146112 (-24425246759471779760512917/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_17 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647690515936748718417642552007660032526563585200539606100232973168528666263729484478167515614968779656330378181459872513238921075470459188502451328282279601620481464026189773885346318809074562716294751109802495601374780315004525640189448026931330 (-24424200945341972401961277/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_18 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647203490413834889219117469267493577367243717119724546035552567432726137030522251122195924475000811446648657642363829998754676639093685142318242481559082281809414972737677690670732681306588877099958159561973636099711219854808735915838416250294402 (-24420939856175557807162917/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_19 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647666865323057362517121479348764728628019896941947327224384982903186598107266957803142905185171376952714779332306978554877007443945748469030735462762001644628296498581396008577415745974363752208994250898459282180772294553854824831327851663757576 (-1221202123935497617465707/290675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_20 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3647758758896960540640807605192877877139777923150864647596701356845075514136085236325440628904668090865197321285057537136423265569351916042644741402393780982736646825088383524516179090442715784455235702751232318583041588232484354290071521528287494 (-24424657910311363030515363/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_21 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3622609352679961808297761013813508296329101277119905455999627639409369937223600438161318873181241646448759749294275300635879156809600110001898622470673163763512337619028086954869722916736858488452098295041263700089773281527376615234609556359123206 (-24256262852217915712012917/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0181_22 : ReplayLeaf 174 9 := (decodeReplayLeaf 16 3643823093612610373942165066840444111532487588245314854537336322678332199028135057640550821081121595570476571230275851535229078152285251514356899290220230847678240635918597009434908092947043844029980829610550235781917956684041246846100634155372674 (-24398305121623620999862917/5813500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0181 : ChartTree 174 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band0Box0181_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band0Box0181_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band0Box0181_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band0Box0181_3)
                      (.split 1 true
                        (.split 2 true
                          (.leaf leaf_relativeHlawka330Band0Box0181_4)
                          (.leaf leaf_relativeHlawka330Band0Box0181_5))
                        (.split 2 true
                          (.leaf leaf_relativeHlawka330Band0Box0181_6)
                          (.leaf leaf_relativeHlawka330Band0Box0181_7)))))))
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0181_8)
                (.leaf leaf_relativeHlawka330Band0Box0181_9)))
            (.split 1 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band0Box0181_10)
                (.split 0 false
                  (.leaf leaf_relativeHlawka330Band0Box0181_11)
                  (.leaf leaf_relativeHlawka330Band0Box0181_12)))
              (.leaf leaf_relativeHlawka330Band0Box0181_13)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0181_14)
              (.leaf leaf_relativeHlawka330Band0Box0181_15))
            (.leaf leaf_relativeHlawka330Band0Box0181_16)))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0181_17)
          (.leaf leaf_relativeHlawka330Band0Box0181_18)))
      (.leaf leaf_relativeHlawka330Band0Box0181_19))
    (.split 0 true
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band0Box0181_20)
        (.leaf leaf_relativeHlawka330Band0Box0181_21))
      (.leaf leaf_relativeHlawka330Band0Box0181_22))

private def supportIndex_relativeHlawka330Band0Box0181 {n : ℕ} (start : ℕ) (h : start+n≤174)
    (j : Fin n) : Fin 174 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0181_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0181.support (supportIndex_relativeHlawka330Band0Box0181 0 (by decide) j)).witness).Valid supportGridRelative529d160n128 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0181_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0181.support (supportIndex_relativeHlawka330Band0Box0181 64 (by decide) j)).witness).Valid supportGridRelative529d160n128 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0181_through174 : ∀ j : Fin 46, ((model_relativeHlawka330Band0Box0181.support (supportIndex_relativeHlawka330Band0Box0181 128 (by decide) j)).witness).Valid supportGridRelative529d160n128 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0181 : ∀ j, ((model_relativeHlawka330Band0Box0181.support j).witness).Valid supportGridRelative529d160n128 (529/369:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0181 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0181_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0181 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0181_through128 a
    rwa [hEq] at hValid
  by_cases ht174 : j.val<174
  · let a : Fin 46 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0181 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0181_through174 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0181_0_valid : leaf_relativeHlawka330Band0Box0181_0.Valid model_relativeHlawka330Band0Box0181 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0181_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_1_valid : leaf_relativeHlawka330Band0Box0181_1.Valid model_relativeHlawka330Band0Box0181 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0181_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_2_valid : leaf_relativeHlawka330Band0Box0181_2.Valid model_relativeHlawka330Band0Box0181 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0181_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_3_valid : leaf_relativeHlawka330Band0Box0181_3.Valid model_relativeHlawka330Band0Box0181 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0181_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_4_valid : leaf_relativeHlawka330Band0Box0181_4.Valid model_relativeHlawka330Band0Box0181 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0181_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_5_valid : leaf_relativeHlawka330Band0Box0181_5.Valid model_relativeHlawka330Band0Box0181 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0181_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_6_valid : leaf_relativeHlawka330Band0Box0181_6.Valid model_relativeHlawka330Band0Box0181 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band0Box0181_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_7_valid : leaf_relativeHlawka330Band0Box0181_7.Valid model_relativeHlawka330Band0Box0181 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0181_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_8_valid : leaf_relativeHlawka330Band0Box0181_8.Valid model_relativeHlawka330Band0Box0181 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0181_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_9_valid : leaf_relativeHlawka330Band0Box0181_9.Valid model_relativeHlawka330Band0Box0181 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0181_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_10_valid : leaf_relativeHlawka330Band0Box0181_10.Valid model_relativeHlawka330Band0Box0181 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0181_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_11_valid : leaf_relativeHlawka330Band0Box0181_11.Valid model_relativeHlawka330Band0Box0181 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0181_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_12_valid : leaf_relativeHlawka330Band0Box0181_12.Valid model_relativeHlawka330Band0Box0181 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0181_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_13_valid : leaf_relativeHlawka330Band0Box0181_13.Valid model_relativeHlawka330Band0Box0181 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0181_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_14_valid : leaf_relativeHlawka330Band0Box0181_14.Valid model_relativeHlawka330Band0Box0181 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0181_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_15_valid : leaf_relativeHlawka330Band0Box0181_15.Valid model_relativeHlawka330Band0Box0181 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0181_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_16_valid : leaf_relativeHlawka330Band0Box0181_16.Valid model_relativeHlawka330Band0Box0181 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0181_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_17_valid : leaf_relativeHlawka330Band0Box0181_17.Valid model_relativeHlawka330Band0Box0181 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0181_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_18_valid : leaf_relativeHlawka330Band0Box0181_18.Valid model_relativeHlawka330Band0Box0181 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0181_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_19_valid : leaf_relativeHlawka330Band0Box0181_19.Valid model_relativeHlawka330Band0Box0181 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0181_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_20_valid : leaf_relativeHlawka330Band0Box0181_20.Valid model_relativeHlawka330Band0Box0181 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0181_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_21_valid : leaf_relativeHlawka330Band0Box0181_21.Valid model_relativeHlawka330Band0Box0181 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0181_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0181_22_valid : leaf_relativeHlawka330Band0Box0181_22.Valid model_relativeHlawka330Band0Box0181 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0181) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box0181_22 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0181 : tree_relativeHlawka330Band0Box0181.Valid model_relativeHlawka330Band0Box0181 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0181_0_valid,⟨leaf_relativeHlawka330Band0Box0181_1_valid,⟨leaf_relativeHlawka330Band0Box0181_2_valid,⟨leaf_relativeHlawka330Band0Box0181_3_valid,⟨⟨leaf_relativeHlawka330Band0Box0181_4_valid,leaf_relativeHlawka330Band0Box0181_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0181_6_valid,leaf_relativeHlawka330Band0Box0181_7_valid⟩⟩⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0181_8_valid,leaf_relativeHlawka330Band0Box0181_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0181_10_valid,⟨leaf_relativeHlawka330Band0Box0181_11_valid,leaf_relativeHlawka330Band0Box0181_12_valid⟩⟩,leaf_relativeHlawka330Band0Box0181_13_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0181_14_valid,leaf_relativeHlawka330Band0Box0181_15_valid⟩,leaf_relativeHlawka330Band0Box0181_16_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0181_17_valid,leaf_relativeHlawka330Band0Box0181_18_valid⟩⟩,leaf_relativeHlawka330Band0Box0181_19_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0181_20_valid,leaf_relativeHlawka330Band0Box0181_21_valid⟩,leaf_relativeHlawka330Band0Box0181_22_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0181 (p : ℝ) (hpa : (1057/320 : ℝ)≤p) (hpb : p≤(529/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1395528451/1162700000 : ℝ) (5167787181/2325400000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0181.orders model_relativeHlawka330Band0Box0181.signs := by
    simpa only [model_relativeHlawka330Band0Box0181,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0181.orders model_relativeHlawka330Band0Box0181.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0181.orders model_relativeHlawka330Band0Box0181.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0181.caps j).Valid (1057/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0180_1_valid
    · exact cap_relativeHlawka330Band0Box0180_0_valid
    · exact cap_relativeHlawka330Band0Box0180_2_valid
    · exact cap_relativeHlawka330Band0Box0181_3_valid
    · exact cap_relativeHlawka330Band0Box0181_4_valid
    · exact cap_relativeHlawka330Band0Box0180_3_valid
    · exact cap_relativeHlawka330Band0Box0180_4_valid
    · exact cap_relativeHlawka330Band0Box0180_5_valid
    · exact cap_relativeHlawka330Band0Box0180_8_valid
  have hExtra : model_relativeHlawka330Band0Box0181.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0181.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0181,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0181.signs i (model_relativeHlawka330Band0Box0181.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0181 p (1057/320 : ℝ) (529/160:ℚ) (529/369:ℚ) supportGridRelative529d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative529d160n128,support_relativeHlawka330Band0Box0181,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0181 valid_relativeHlawka330Band0Box0181
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1057/320 : ℝ)≤p) (hb : p≤(529/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1395528451/1162700000 : ℝ) (5167787181/2325400000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0180 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0181 p ha hb X h he ht

#print axioms solution
