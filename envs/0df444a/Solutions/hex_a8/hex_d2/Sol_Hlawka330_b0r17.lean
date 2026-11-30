-- Prove2me | solution 1 for Hlawka330.b0r17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:55:11.046689+00:00
-- url     : https://prove2.me/submissions/4f427a08-4833-4ca6-a20b-e9861cbd2036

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
private def cap_relativeHlawka330Band0Box0170_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000213/10000000000000:ℚ),(251761/100000000:ℚ),(251761/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0170_0_valid : cap_relativeHlawka330Band0Box0170_0.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0170_0) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1299843/1250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0170_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9975330687713/10000000000000:ℚ),(1112653/50000000:ℚ),(251579/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0170_1_valid : cap_relativeHlawka330Band0Box0170_1.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0170_1) (p:=(1057/320:ℚ)) (caps:=![⟨(1299843/1250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1299843/1250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0170_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000009947/10000000000000:ℚ),(1238533/100000000:ℚ),(251761/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0170_2_valid : cap_relativeHlawka330Band0Box0170_2.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0170_2) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1299843/1250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0170_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975330687713/10000000000000:ℚ),(251579/100000000:ℚ),(1112653/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0170_3_valid : cap_relativeHlawka330Band0Box0170_3.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0170_3) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(25660233253/2500000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(25660233253/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0170_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000009947/10000000000000:ℚ),(251761/100000000:ℚ),(1238533/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0170_4_valid : cap_relativeHlawka330Band0Box0170_4.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0170_4) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(25660233253/2500000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(25660233253/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0170_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975330687713/10000000000000:ℚ),(1237641/100000000:ℚ),(1112653/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0170_5_valid : cap_relativeHlawka330Band0Box0170_5.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0170_5) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(25660233253/2500000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(25660233253/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0170_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000009947/10000000000000:ℚ),(1238533/100000000:ℚ),(1238533/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0170_6_valid : cap_relativeHlawka330Band0Box0170_6.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0170_6) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(25660233253/2500000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(25660233253/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0170_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9975330687713/10000000000000:ℚ),(1112653/50000000:ℚ),(1237641/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0170_7_valid : cap_relativeHlawka330Band0Box0170_7.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0170_7) (p:=(1057/320:ℚ)) (caps:=![⟨(1299843/1250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(25660233253/2500000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25660233253/2500000000000:ℚ),(25660233253/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0170 : ChartReplay 128 52 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative529d160n128 (by decide) (529/369:ℚ) 90985754390962389179825238524567843797168710849278537954158606657106140452120343681104878802286697335260676836606314707286005596673506506659427199348254735995387826158062971084247352501319162149064365006665541384027481918115491185603569657553410490870324918562923721422594922846041980674873982055893829382297970842200590083244891500712152581925156989531919830366900429331411070157673774867979611060518006831076391424452833719963841499991083382539156552874360633531724007914022250859167787831835047276432742403235641945475095970413316359441092927477252394597521915864065580860104219377516778264419321681120525372503242279095577505939077644727181416077981012346281813583415807951300631084598985018369722790587540792448895024085318272933306417412175678886182899758333863330619954770709455766409615107872770937423677523764262554312384633063134887697627040027772754933089670639885898868161723684689830790045033666852331046619940618049245872699385154128940985243065542057432141893611107965855661747839361115378614018215039320655984591534516996272270250316589992925802590163823108685952252784792292235003551107836539837242746885517746932728229693462390670329924578782232590958086708105656973089508373923831005323575226337176449238335084136960216986490295261829539134088641443133290623197649506058107509578946735072288155697937810483679425289710255864992 j.val
  caps := ![cap_relativeHlawka330Band0Box0170_0,cap_relativeHlawka330Band0Box0170_1,cap_relativeHlawka330Band0Box0170_2,cap_relativeHlawka330Band0Box0170_3,cap_relativeHlawka330Band0Box0170_4,cap_relativeHlawka330Band0Box0170_5,cap_relativeHlawka330Band0Box0170_6,cap_relativeHlawka330Band0Box0170_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0170_0 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3647769099528718032358396685964858392224323124488820691106346299443126072194993922207182564739588172179280777670726066760994649376868725376067011893773561251392175801918964663866865496053889073763679040770731038938738785776133412670878704026423552 (-24424727303174277475961277/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0170_1 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3644908495290080612549954680057813936368021154444275567505865316106706452247184888845572718310596219531641755092955588393577007874271936705451308232897060395938641830808307288765157862449363380002619228979123869513417972526164834072790395295535360 (-3050696621603196379610169/726687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0170_2 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3644443245001798906863183074140926461141835540051121980997709306982578962501625623337330513600517363522968286244100000601441386404843727655440057377252496268800891201938458715649123120891174584926723207878936024001276158869672422586175566463799552 (-12201229078706643334530027/2906750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0170_3 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3646202558934824583241741357971733057510237979743871053559533656790807487932536415660386206621090817475050030549052409979306510587890126022950689830417412131538415382374850209086958949479362013181621086698536014107304726340340080540003739680678018 (-1220711889275457903453207/290675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0170_4 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3645392968213719735215680699214894301603436838952957655446007150815207212635488077661836335967248298415272318931606698470340776013715352668333918336947637336963451561847272358152247813178898967683421840460351817480247582375154053518404712391414020 (-12204408359270735620365363/2906750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0170_5 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3646964744240820544041999025609128377266302853335703964744747378302289653054111933818401548354282751055180912757397507176361155600378999797072221772574497470351025651281917256653440630820460095783441812122128650073171615113221243280596403466703108 (-1220967070765452352548207/290675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0170_6 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3646839041749987576411209673687684113195370034816751783091732699298927697951651964037374406213677902776152998548937240955124775829588241885099407076887784992101089280500869626252591227221020756505726182781356245301125510650229105167973702210044032 (-24418499502737385697023777/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0170_7 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3642491470292818850493955511118814109373882940769184290151352353186052346445053328242510772803182998532629609959373845613507050933817267839906544097542957094544647735754477469432280609153179686498061250042010384799831443556885096844057138645848192 (-12194694560189187796305027/2906750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0170_8 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3644302409243835881294037964030328338239330344887195103559748543110240105280306134725600859672146440393878586618627243934055562211989137803287324226640228900809513947512005909415409297544605911292193580068382740632828174074321439623809180098723968 (-1220075777925605746428207/290675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0170_9 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3645629682726086924283461240019569440779417825130104705104238300397639078579215629792052812989882897005517201603582712211240953286506866159117410366433617876616954907973435460801437104123515118198688170898821936612367446111894249242195364582776960 (-12205200941490976042698777/2906750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0170_10 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3644336556770872962333563258516211350330541340122479848341344181521909747842189902843614487157555467063438275313542659380585637133358900814616134770966398123164896531686458127365331127970952980621986077428792076511850623193311193987627882635042944 (-24401743535393129747415363/5813500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0170 : ChartTree 52 8 :=
  .split 0 false
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band0Box0170_0)
              (.leaf leaf_relativeHlawka330Band0Box0170_1))
            (.leaf leaf_relativeHlawka330Band0Box0170_2))
          (.leaf leaf_relativeHlawka330Band0Box0170_3))
        (.leaf leaf_relativeHlawka330Band0Box0170_4))
      (.leaf leaf_relativeHlawka330Band0Box0170_5))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0170_6)
            (.leaf leaf_relativeHlawka330Band0Box0170_7))
          (.leaf leaf_relativeHlawka330Band0Box0170_8))
        (.leaf leaf_relativeHlawka330Band0Box0170_9))
      (.leaf leaf_relativeHlawka330Band0Box0170_10))

private theorem support_relativeHlawka330Band0Box0170 : ∀ j, ((model_relativeHlawka330Band0Box0170.support j).witness).Valid supportGridRelative529d160n128 (529/369:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band0Box0170_0_valid : leaf_relativeHlawka330Band0Box0170_0.Valid model_relativeHlawka330Band0Box0170 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0170) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0170_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0170_1_valid : leaf_relativeHlawka330Band0Box0170_1.Valid model_relativeHlawka330Band0Box0170 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0170) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0170_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0170_2_valid : leaf_relativeHlawka330Band0Box0170_2.Valid model_relativeHlawka330Band0Box0170 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0170) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0170_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0170_3_valid : leaf_relativeHlawka330Band0Box0170_3.Valid model_relativeHlawka330Band0Box0170 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0170) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0170_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0170_4_valid : leaf_relativeHlawka330Band0Box0170_4.Valid model_relativeHlawka330Band0Box0170 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0170) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0170_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0170_5_valid : leaf_relativeHlawka330Band0Box0170_5.Valid model_relativeHlawka330Band0Box0170 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0170) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0170_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0170_6_valid : leaf_relativeHlawka330Band0Box0170_6.Valid model_relativeHlawka330Band0Box0170 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0170) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0170_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0170_7_valid : leaf_relativeHlawka330Band0Box0170_7.Valid model_relativeHlawka330Band0Box0170 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0170) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0170_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0170_8_valid : leaf_relativeHlawka330Band0Box0170_8.Valid model_relativeHlawka330Band0Box0170 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0170) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0170_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0170_9_valid : leaf_relativeHlawka330Band0Box0170_9.Valid model_relativeHlawka330Band0Box0170 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0170) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0170_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0170_10_valid : leaf_relativeHlawka330Band0Box0170_10.Valid model_relativeHlawka330Band0Box0170 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0170) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0170_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0170 : tree_relativeHlawka330Band0Box0170.Valid model_relativeHlawka330Band0Box0170 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0170_0_valid,leaf_relativeHlawka330Band0Box0170_1_valid⟩,leaf_relativeHlawka330Band0Box0170_2_valid⟩,leaf_relativeHlawka330Band0Box0170_3_valid⟩,leaf_relativeHlawka330Band0Box0170_4_valid⟩,leaf_relativeHlawka330Band0Box0170_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0170_6_valid,leaf_relativeHlawka330Band0Box0170_7_valid⟩,leaf_relativeHlawka330Band0Box0170_8_valid⟩,leaf_relativeHlawka330Band0Box0170_9_valid⟩,leaf_relativeHlawka330Band0Box0170_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0170 (p : ℝ) (hpa : (1057/320 : ℝ)≤p) (hpb : p≤(529/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1395528451/1162700000 : ℝ) (5167787181/2325400000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0170.orders model_relativeHlawka330Band0Box0170.signs := by
    simpa only [model_relativeHlawka330Band0Box0170,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0170.orders model_relativeHlawka330Band0Box0170.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0170.orders model_relativeHlawka330Band0Box0170.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0170.caps j).Valid (1057/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0170_0_valid
    · exact cap_relativeHlawka330Band0Box0170_1_valid
    · exact cap_relativeHlawka330Band0Box0170_2_valid
    · exact cap_relativeHlawka330Band0Box0170_3_valid
    · exact cap_relativeHlawka330Band0Box0170_4_valid
    · exact cap_relativeHlawka330Band0Box0170_5_valid
    · exact cap_relativeHlawka330Band0Box0170_6_valid
    · exact cap_relativeHlawka330Band0Box0170_7_valid
  have hExtra : model_relativeHlawka330Band0Box0170.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0170.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0170,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0170.signs i (model_relativeHlawka330Band0Box0170.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0170 p (1057/320 : ℝ) (529/160:ℚ) (529/369:ℚ) supportGridRelative529d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative529d160n128,support_relativeHlawka330Band0Box0170,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0170 valid_relativeHlawka330Band0Box0170
private def cap_relativeHlawka330Band0Box0171_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002313/10000000000000:ℚ),(51029/100000000:ℚ),(251761/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0171_0_valid : cap_relativeHlawka330Band0Box0171_0.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0171_0) (p:=(1057/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(1053516113/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1053516113/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0171_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997490852313/10000000000000:ℚ),(452493/100000000:ℚ),(251743/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0171_2_valid : cap_relativeHlawka330Band0Box0171_2.Valid (1057/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0171_2) (p:=(1057/320:ℚ)) (caps:=![⟨(1053516113/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1053516113/10000000000000:ℚ),(1299843/1250000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1299843/1250000000:ℚ),(1299843/1250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0171 : ChartReplay 128 106 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative529d160n128 (by decide) (529/369:ℚ) 90197170566734652134532636760932579152763751131461742927371781506860084739311676220287511822482929460293885774029223309319881597178978572736855272642281474040559055242994155254884119152117833389124610904595694647890464778610848108213192962650446379949381877384167971564990821680487400933860344494621745291420994962995830303111740996289783361487787624951952478153308371491521839225350172762876595917948551601125752932250076655113757544127192926691105528306934050632620196318407889097614429404151308206380146723806837892554574355758027327178303348127069234682761066057430634043454380678589575309675376701984997507647569487433897269963133156934760392731798456407146822219699052653131288780664311190817129409346740408076136281753384385620766845790585654557571233119900284876740016973099742584282492119082939478092511100069735583699982390349952182514568947989947528199812254814794293243973613119806024899996022512393711438124148823466765104294961263300324370249841956332346733788343753930757358863099759778928669976964189670525817078888941478368649483937103416243985972484006846446790986095159798637830818798695144312765346157321334539756806205998542506301391457399902010602046223694711947202771182870444361481478499410605614329854565659381915359274637364184831932303995169618300037404899483961720686985640243517347293258528985481933594903667208486265725654674340490622478114327557057618851228888626727533513707552999292798393175854481351055265594012383279423397207015416288932867603850883093351616586741613373931757291212731841342217620801035895948361870124737116564124846113109216628500566751109337516355077969136253854350860156483781802100733188258299569338703355506131127231364530297886036196440104149689818223619315311522318898135800173636781966503839357829090989568959650721090376936850768808641210855265582431622743597795701933412876925482839265501968115144480223738074156800863373899064360506796802422547586981455566548543116064908398906671814484930245556752150787833010375313801414135136811802925459044470875914864746614161805526977490695463408514638832944516978381182905163239840020093627840183899221741957027731742112856554588304740002609852298160479710352434023720031756917409317892324404695231570599493928523172588319518166251280799947135010231689789349146709442658046922124503509050727688000001629442650129094396288683270766129239002739855074737248957983652222929865042438071290807068924309348593037454490732841188518757498588394593424081959276970812920772962237591178716894639656331623061562043023506774219266789161404830410264520132516539391755654294050895368226792196735443409020597884274622476873637954163428242967379554404496302647101417487836915951090384391828666834904602334834008766759907108198424214241456204402342345181508593 j.val
  caps := ![cap_relativeHlawka330Band0Box0171_0,cap_relativeHlawka330Band0Box0170_0,cap_relativeHlawka330Band0Box0171_2,cap_relativeHlawka330Band0Box0170_3,cap_relativeHlawka330Band0Box0170_1,cap_relativeHlawka330Band0Box0170_2,cap_relativeHlawka330Band0Box0170_7,cap_relativeHlawka330Band0Box0170_6,cap_relativeHlawka330Band0Box0170_5,cap_relativeHlawka330Band0Box0170_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0171_0 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3647697809077534568249636836511247382232594517127703642929204771973221168616725102563820693580333296464569128205598458547979447117064446680943996940070903800652729359502460605903009378341393333390639003575257284008486048105087625110620758727000193 (-12212124696921162118976727/2906750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_1 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3647608025305073082300581924305321841306980085932509950831759521001853863887927755279901409774595442547043923445553605778857567091292247854883923603690418281341561917360762613279596540637956864096398870166420641964705698724369666192304501894844674 (-24423648901639524972461277/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_2 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3647518658283513969771097636303130626450267391124595343413235555120759988976027995979722974997689069258904236691015451949488261285725443540937598939708038767421311695189961110857841177035821794464653131491054504874732504374368502503391827631968514 (-24423050197901768570976531/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_3 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3647783711857220894119713108316984678497566204544732410755716144144417602088336644482511841383251728650636982325786205828526304809738706868726830156929034770597627962178265173344118135431961827367314227063399665431047411245373964335200995183071490 (-12212412529294348473192177/2906750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_4 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3642620897494838583476169771341560471010724095609318415863732998493462912721004043566814008713099578654318444349508409498242198924333416333099580626407108644982992069464514281911504528061965522086856062134764784146878175693226201504816242099130625 (-12195127757190133039455027/2906750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_5 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3646621445685252680074955820119118374047480018143269529525660508829070201576850443331175548734747548105384228493613594131987581967651582156278158903701097667030255833521428770711982352217198485175817976476212025806379847128758564646335367621808385 (-24417042852010124127761277/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_6 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3642167654841922175954243039632125974286436028723532658061110006095072538305210390723616600643576837266913414754644088544007693559155608120215225674838633804148619911404228230852360196434393286070806653924234920410387767661191973502819103887233281 (-24387220981328648889048777/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_7 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3646809452435941634475537185909068125040332370135414069991202620896514178007803207010535102402545935520339302918718716714586346274540959678235152561224529112813342321000544966034923316740945061503043646395782222717182460319862767371788330973425792 (-24418301187394291787921331/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_8 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3645929378718527381634380560490292006141248162189997813594960105449091860730504585905406635361578140968714817976334302998618497368948637890871019759525895303051495535122929484975263984468473572823073280830020586298719803656359984688322679395479680 (-24412409121682412940851223/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_9 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3643929000435594739030433835148070758795827188579329955995073266908869028744804306886270550244909980035696048317635669317785272786151995309211033041723021397754764572061259424736262580848730665176907303594981440685263782776335461044865817799201028 (-24399014334154264470562917/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_10 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3646404839403909534358690208478302783178107255155096432067424004060868081612824500528588748250804655032616606644244381528236117111174300912875938964652164279036134430051422559679445165679896776810300061555973006220487069218722081478866653875704065 (-24415591896389058789975417/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_11 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3646269030703702372324698456876751636125564696530312182749208794298518821567430304507745660194605965085198270608326584460075062511907222026992613841023142639534341233107386161952825164460914081843035353759247092884364409820510884088592675130740996 (-24414682963294186267537083/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_12 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3643902693034902602688188482668475111734500946140129432682237268984732640265458627142690253040694226877422668936544379671867969879578171302011052065956674235008151061603693926135474129583948030148035622865304613635050845791613090041421174791901445 (-12199419388844725392015363/2906750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_13 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3646793016822241890709485424957347466970285849800892227382978780083172879914181830636056891213842331203548708429595039761321272153971174689547328861225471392954983716408315518910162325067184572575454949725346303127544568502043609594774922930540674 (-1220909569826617421418207/290675000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_14 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3645557715054688340994412123149447947624329052670328185352446465758488587590121947670016151762125959310269999875092738451776552083964762725712604235958891750761900434415015769274837916703050441450211319117582920262688319168730630015803907523412098 (-24409919828972326083562917/5813500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_15 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3643077630436559148238950678248126848498191984642327942374484569969031976154967355741868439145381906627462524812075890162206655499784684958857178517768917794777440001777835052735317580823963571428055041125961615593549293273918967579707956248293506 (-12196656970770702506073777/2906750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0171_16 : ReplayLeaf 106 10 := (decodeReplayLeaf 16 3646415440504980485672286041487862492805102410417731084321948145431664301406303008173357051042262437452511266539963139468352581975849625325411474755315963153872122511801960784970430756018040466144905564826910775553435512666824856816009525272072322 (-24415663341334039674165363/5813500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0171 : ChartTree 106 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band0Box0171_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band0Box0171_1)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka330Band0Box0171_2)
                    (.leaf leaf_relativeHlawka330Band0Box0171_3))))
              (.leaf leaf_relativeHlawka330Band0Box0171_4))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band0Box0171_5)
              (.leaf leaf_relativeHlawka330Band0Box0171_6)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0171_7)
              (.leaf leaf_relativeHlawka330Band0Box0171_8))
            (.leaf leaf_relativeHlawka330Band0Box0171_9)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band0Box0171_10)
          (.leaf leaf_relativeHlawka330Band0Box0171_11)))
      (.leaf leaf_relativeHlawka330Band0Box0171_12))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0171_13)
          (.leaf leaf_relativeHlawka330Band0Box0171_14))
        (.leaf leaf_relativeHlawka330Band0Box0171_15))
      (.leaf leaf_relativeHlawka330Band0Box0171_16))

private def supportIndex_relativeHlawka330Band0Box0171 {n : ℕ} (start : ℕ) (h : start+n≤106)
    (j : Fin n) : Fin 106 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0171_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0171.support (supportIndex_relativeHlawka330Band0Box0171 0 (by decide) j)).witness).Valid supportGridRelative529d160n128 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0171_through106 : ∀ j : Fin 42, ((model_relativeHlawka330Band0Box0171.support (supportIndex_relativeHlawka330Band0Box0171 64 (by decide) j)).witness).Valid supportGridRelative529d160n128 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0171 : ∀ j, ((model_relativeHlawka330Band0Box0171.support j).witness).Valid supportGridRelative529d160n128 (529/369:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0171 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0171_through64 a
    rwa [hEq] at hValid
  by_cases ht106 : j.val<106
  · let a : Fin 42 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0171 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0171_through106 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0171_0_valid : leaf_relativeHlawka330Band0Box0171_0.Valid model_relativeHlawka330Band0Box0171 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0171_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_1_valid : leaf_relativeHlawka330Band0Box0171_1.Valid model_relativeHlawka330Band0Box0171 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0171_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_2_valid : leaf_relativeHlawka330Band0Box0171_2.Valid model_relativeHlawka330Band0Box0171 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0171_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_3_valid : leaf_relativeHlawka330Band0Box0171_3.Valid model_relativeHlawka330Band0Box0171 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0171_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_4_valid : leaf_relativeHlawka330Band0Box0171_4.Valid model_relativeHlawka330Band0Box0171 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0171_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_5_valid : leaf_relativeHlawka330Band0Box0171_5.Valid model_relativeHlawka330Band0Box0171 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band0Box0171_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_6_valid : leaf_relativeHlawka330Band0Box0171_6.Valid model_relativeHlawka330Band0Box0171 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0171_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_7_valid : leaf_relativeHlawka330Band0Box0171_7.Valid model_relativeHlawka330Band0Box0171 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0171_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_8_valid : leaf_relativeHlawka330Band0Box0171_8.Valid model_relativeHlawka330Band0Box0171 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0171_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_9_valid : leaf_relativeHlawka330Band0Box0171_9.Valid model_relativeHlawka330Band0Box0171 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0171_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_10_valid : leaf_relativeHlawka330Band0Box0171_10.Valid model_relativeHlawka330Band0Box0171 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0171_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_11_valid : leaf_relativeHlawka330Band0Box0171_11.Valid model_relativeHlawka330Band0Box0171 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0171_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_12_valid : leaf_relativeHlawka330Band0Box0171_12.Valid model_relativeHlawka330Band0Box0171 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0171_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_13_valid : leaf_relativeHlawka330Band0Box0171_13.Valid model_relativeHlawka330Band0Box0171 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0171_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_14_valid : leaf_relativeHlawka330Band0Box0171_14.Valid model_relativeHlawka330Band0Box0171 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0171_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_15_valid : leaf_relativeHlawka330Band0Box0171_15.Valid model_relativeHlawka330Band0Box0171 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0171_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0171_16_valid : leaf_relativeHlawka330Band0Box0171_16.Valid model_relativeHlawka330Band0Box0171 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0171) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0171_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0171 : tree_relativeHlawka330Band0Box0171.Valid model_relativeHlawka330Band0Box0171 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0171_0_valid,⟨leaf_relativeHlawka330Band0Box0171_1_valid,⟨leaf_relativeHlawka330Band0Box0171_2_valid,leaf_relativeHlawka330Band0Box0171_3_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box0171_4_valid⟩,⟨leaf_relativeHlawka330Band0Box0171_5_valid,leaf_relativeHlawka330Band0Box0171_6_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0171_7_valid,leaf_relativeHlawka330Band0Box0171_8_valid⟩,leaf_relativeHlawka330Band0Box0171_9_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0171_10_valid,leaf_relativeHlawka330Band0Box0171_11_valid⟩⟩,leaf_relativeHlawka330Band0Box0171_12_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0171_13_valid,leaf_relativeHlawka330Band0Box0171_14_valid⟩,leaf_relativeHlawka330Band0Box0171_15_valid⟩,leaf_relativeHlawka330Band0Box0171_16_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0171 (p : ℝ) (hpa : (1057/320 : ℝ)≤p) (hpb : p≤(529/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1395528451/1162700000 : ℝ) (5167787181/2325400000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0171.orders model_relativeHlawka330Band0Box0171.signs := by
    simpa only [model_relativeHlawka330Band0Box0171,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0171.orders model_relativeHlawka330Band0Box0171.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0171.orders model_relativeHlawka330Band0Box0171.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0171.caps j).Valid (1057/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0171_0_valid
    · exact cap_relativeHlawka330Band0Box0170_0_valid
    · exact cap_relativeHlawka330Band0Box0171_2_valid
    · exact cap_relativeHlawka330Band0Box0170_3_valid
    · exact cap_relativeHlawka330Band0Box0170_1_valid
    · exact cap_relativeHlawka330Band0Box0170_2_valid
    · exact cap_relativeHlawka330Band0Box0170_7_valid
    · exact cap_relativeHlawka330Band0Box0170_6_valid
    · exact cap_relativeHlawka330Band0Box0170_5_valid
    · exact cap_relativeHlawka330Band0Box0170_4_valid
  have hExtra : model_relativeHlawka330Band0Box0171.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0171.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0171,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0171.signs i (model_relativeHlawka330Band0Box0171.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0171 p (1057/320 : ℝ) (529/160:ℚ) (529/369:ℚ) supportGridRelative529d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative529d160n128,support_relativeHlawka330Band0Box0171,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0171 valid_relativeHlawka330Band0Box0171
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1057/320 : ℝ)≤p) (hb : p≤(529/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1395528451/1162700000 : ℝ) (5167787181/2325400000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0170 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0171 p ha hb X h he ht

#print axioms solution
