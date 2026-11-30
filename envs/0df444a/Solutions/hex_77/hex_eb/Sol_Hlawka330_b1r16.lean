-- Prove2me | solution 1 for Hlawka330.b1r16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:48:30.635933+00:00
-- url     : https://prove2.me/submissions/b9940a1e-8382-4b9f-bd53-40071e0f5cf1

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

def gridExponentsRelative537d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111465708229, 10111465708232), (10223298739553, 10223298739556), (10335497464895, 10335497464898),
  (10448060274808, 10448060274811), (10560985579085, 10560985579088), (10674271806388, 10674271806391), (10787917403888, 10787917403891),
  (10901920836905, 10901920836908), (11016280588569, 11016280588572), (11130995159481, 11130995159484), (11246063067389, 11246063067392),
  (11361482846868, 11361482846871), (11477253049013, 11477253049016), (11593372241132, 11593372241135), (11709839006455, 11709839006458),
  (11826651943846, 11826651943849), (11943809667522, 11943809667525), (12061310806781, 12061310806784), (12179154005736, 12179154005739),
  (12297337923054, 12297337923057), (12415861231701, 12415861231704), (12534722618697, 12534722618700), (12653920784875, 12653920784878),
  (12773454444640, 12773454444643), (12893322325746, 12893322325749), (13013523169063, 13013523169066), (13134055728366, 13134055728369),
  (13254918770112, 13254918770115), (13376111073234, 13376111073237), (13497631428940, 13497631428943), (13619478640504, 13619478640507),
  (13741651523078, 13741651523081), (13864148903496, 13864148903499), (13986969620089, 13986969620092), (14110112522500, 14110112522503),
  (14233576471510, 14233576471513), (14357360338854, 14357360338857), (14481463007060, 14481463007063), (14605883369272, 14605883369275),
  (14730620329094, 14730620329097), (14855672800423, 14855672800426), (14981039707296, 14981039707299), (15106719983735, 15106719983738),
  (15232712573596, 15232712573599), (15359016430422, 15359016430425), (15485630517298, 15485630517301), (15612553806711, 15612553806714),
  (15739785280410, 15739785280413), (15867323929271, 15867323929274), (15995168753163, 15995168753166), (16123318760819, 16123318760822),
  (16251772969708, 16251772969711), (16380530405911, 16380530405914), (16509590103994, 16509590103997), (16638951106893, 16638951106896),
  (16768612465794, 16768612465797), (16898573240016, 16898573240019), (17028832496900, 17028832496903), (17159389311695, 17159389311698),
  (17290242767452, 17290242767455), (17421391954915, 17421391954918), (17552835972418, 17552835972421), (17684573925779, 17684573925782),
  (17816604928200, 17816604928203), (17948928100171, 17948928100174), (18081542569368, 18081542569371), (18214447470560, 18214447470563),
  (18347641945516, 18347641945519), (18481125142909, 18481125142912), (18614896218230, 18614896218233), (18748954333699, 18748954333702),
  (18883298658174, 18883298658177), (19017928367068, 19017928367071), (19152842642266, 19152842642269), (19288040672040, 19288040672043),
  (19423521650969, 19423521650972), (19559284779860, 19559284779863), (19695329265668, 19695329265671), (19831654321421, 19831654321424),
  (19968259166142, 19968259166145), (20105143024777, 20105143024780), (20242305128120, 20242305128123), (20379744712744, 20379744712747),
  (20517461020927, 20517461020930), (20655453300584, 20655453300587), (20793720805199, 20793720805202), (20932262793759, 20932262793762),
  (21071078530686, 21071078530689), (21210167285772, 21210167285775), (21349528334118, 21349528334121), (21489160956068, 21489160956071),
  (21629064437150, 21629064437153), (21769238068012, 21769238068015), (21909681144366, 21909681144369), (22050392966926, 22050392966929),
  (22191372841352, 22191372841355), (22332620078194, 22332620078197), (22474133992832, 22474133992835), (22615913905425, 22615913905428),
  (22757959140855, 22757959140858), (22900269028674, 22900269028677), (23042842903052, 23042842903055), (23185680102722, 23185680102725),
  (23328779970933, 23328779970936), (23472141855400, 23472141855403), (23615765108249, 23615765108252), (23759649085977, 23759649085980),
  (23903793149397, 23903793149400), (24048196663591, 24048196663594), (24192858997871, 24192858997874), (24337779525724, 24337779525727),
  (24482957624771, 24482957624774), (24628392676726, 24628392676729), (24774084067345, 24774084067348), (24920031186389, 24920031186392),
  (25066233427578, 25066233427581), (25212690188552, 25212690188555), (25359400870825, 25359400870828), (25506364879752, 25506364879755),
  (25653581624480, 25653581624483), (25801050517917, 25801050517920), (25948770976686, 25948770976689), (26096742421092, 26096742421095),
  (26244964275082, 26244964275085), (26393435966205, 26393435966208), (26542156925581, 26542156925584), (26691126587861, 26691126587864),
  (26840344391191, 26840344391194)
]

def supportGridRelative537d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative537d160n128[i.val]!⟩

theorem supportGridValidRelative537d160n128 : supportGridRelative537d160n128.Valid (537/377:ℚ) (537/377:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1073/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2296342572367/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (63221098027/400000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12296342572367/10000000000000 : ℝ) ^ (1073/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12296342572367/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1073/320:ℚ)) ⟨12296342572367, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6938435011521/5000000000000 : ℝ) ^ (1073/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6938435011521/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1073/320:ℚ)) ⟨6938435011521, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1073/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(547518619/449318750:ℚ),(19626744243/8986375000:ℚ),(720403/1000000:ℚ),(2296342572367/10000000000000:ℚ),(63221098027/400000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0160_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(55881/25000000:ℚ),(55881/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0160_0_valid : cap_relativeHlawka330Band1Box0160_0.Valid (1073/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0160_0) (p:=(1073/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩,⟨(9371872841/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9371872841/10000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0160_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000663/2500000000000:ℚ),(43761/100000000:ℚ),(55881/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0160_1_valid : cap_relativeHlawka330Band1Box0160_1.Valid (1073/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0160_1) (p:=(1073/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩,⟨(458569523/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(458569523/5000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0160_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997752977283/10000000000000:ℚ),(201643/50000000:ℚ),(223509/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0160_2_valid : cap_relativeHlawka330Band1Box0160_2.Valid (1073/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0160_2) (p:=(1073/320:ℚ)) (caps:=![⟨(458569523/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(458569523/5000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩,⟨(9371872841/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9371872841/10000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0160_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2500000000663/2500000000000:ℚ),(55881/25000000:ℚ),(43761/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0160_3_valid : cap_relativeHlawka330Band1Box0160_3.Valid (1073/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0160_3) (p:=(1073/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(458569523/5000000000000:ℚ)⟩,⟨(9371872841/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9371872841/10000000000000:ℚ),(458569523/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0160_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9997752977283/10000000000000:ℚ),(223509/100000000:ℚ),(201643/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0160_4_valid : cap_relativeHlawka330Band1Box0160_4.Valid (1073/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0160_4) (p:=(1073/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(458569523/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩,⟨(9371872841/10000000000000:ℚ),(458569523/5000000000000:ℚ)⟩,⟨(9371872841/10000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0160_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4988561464467/5000000000000:ℚ),(205369/10000000:ℚ),(223377/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0160_5_valid : cap_relativeHlawka330Band1Box0160_5.Valid (1073/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0160_5) (p:=(1073/320:ℚ)) (caps:=![⟨(9371872841/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9371872841/10000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩,⟨(47883688391/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(47883688391/5000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0160_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4988561464467/5000000000000:ℚ),(223377/100000000:ℚ),(205369/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0160_6_valid : cap_relativeHlawka330Band1Box0160_6.Valid (1073/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0160_6) (p:=(1073/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(47883688391/5000000000000:ℚ)⟩,⟨(9371872841/10000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩,⟨(9371872841/10000000000000:ℚ),(47883688391/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0160_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001967/5000000000000:ℚ),(1138607/100000000:ℚ),(55881/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0160_7_valid : cap_relativeHlawka330Band1Box0160_7.Valid (1073/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0160_7) (p:=(1073/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩,⟨(47883688391/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(47883688391/5000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0160_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977122934519/10000000000000:ℚ),(205369/10000000:ℚ),(568931/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0160_8_valid : cap_relativeHlawka330Band1Box0160_8.Valid (1073/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0160_8) (p:=(1073/320:ℚ)) (caps:=![⟨(9371872841/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9371872841/10000000000000:ℚ),(47883688391/5000000000000:ℚ)⟩,⟨(47883688391/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(47883688391/5000000000000:ℚ),(47883688391/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0160_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001967/5000000000000:ℚ),(1138607/100000000:ℚ),(1138607/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0160_9_valid : cap_relativeHlawka330Band1Box0160_9.Valid (1073/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0160_9) (p:=(1073/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(47883688391/5000000000000:ℚ)⟩,⟨(47883688391/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(47883688391/5000000000000:ℚ),(47883688391/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0160_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977122934519/10000000000000:ℚ),(568931/50000000:ℚ),(205369/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0160_10_valid : cap_relativeHlawka330Band1Box0160_10.Valid (1073/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0160_10) (p:=(1073/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(47883688391/5000000000000:ℚ)⟩,⟨(47883688391/5000000000000:ℚ),(9371872841/10000000000000:ℚ)⟩,⟨(47883688391/5000000000000:ℚ),(47883688391/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0160 : ChartReplay 128 112 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative537d160n128 (by decide) (537/377:ℚ) 18980391378861791296594019031843219458065876179369445699435223863262272828617311944449085420824765697733281004426707349715522911762771885725291769504565424194806533493999927171297294551273295784484425369422765764902979945629298608476244330158175738749594183117973826872423447107034369795809890628773037604332448849035928295343308927417816622203597783365793575826591876155120993146458082744828955075941416739928016393260060306165011770614648285198198395026809762676638723085033640680718204551949438562508000044754782029867255220503534789693213827501798896720801395783804393185438382811766890620559190074038839695377632140546530311197157244788194509094582766093148387729853766028819892117627267214066243335616127663669984344969433578062294256654898883110317149065738782541435391373364758689816699985135341293331065913633693896779790699388535015255333152334204976778344302624854582793700491788120319669383554867808057589290623922432393217806263891108299825711461622247941967517515000787430402778388321896385479403221543504347564214715308751736993868605461947620857797832726605852062539007687654424152071328661777102585439234072909244875492284515651591817052046665062586383300289009249268950788658916363442917780546772032464833788845250469055642589671032384978290692102820347428289110929545252808944531420957747524752559726446075329447911433489127790883580734679714499585241232911954236276548551919036212935776345203984646794485125938359138156553170217153577161110673756473433875585235949632510407521106354912462522950199373221819512168154546608780276513647851810781135455140303530127196183554003602266384577275482451839783856925388396563922281107176896652236404444840307767027977464992632565887781231679332253726503165927646860709334986987427165555762276570512897646121219268682876847992707233435330953314083069214077271594126426233371535941512661892868036487331289830009394358757118878623332687383129641770660819761236356280924764512513455754080729405578583523484805707674192811634867642937092048782059440617968463960813403707716306579053452505340667343040995897045047398412517886785912676004135886316147934689440078154737401227626754485194895448632957405989319987955526065249654718749538045425720371233070960048555726891181705235610805375532205943284236757988970947776827376494578538382915949926003263655186579994127946066313308287240118336071615164794839180847859945898055583336142368092835460207147876933781627698080311714980840226031767384973112684016770165978425490600980209855153743173221938284590915061568276090599885109951188708328389954169656304103158814534836935965681019164515701122497350241318268948783333565243031469128462719638982298314064271517914768704349479901611714865367825984808380117627649936022202659748590179708207767506251100145770716150162198914977994051940294543228814990086075481904315685597402089287538248035487545819938345857142445164076572441330889148947408912891873123273 j.val
  caps := ![cap_relativeHlawka330Band1Box0160_0,cap_relativeHlawka330Band1Box0160_1,cap_relativeHlawka330Band1Box0160_2,cap_relativeHlawka330Band1Box0160_3,cap_relativeHlawka330Band1Box0160_4,cap_relativeHlawka330Band1Box0160_5,cap_relativeHlawka330Band1Box0160_6,cap_relativeHlawka330Band1Box0160_7,cap_relativeHlawka330Band1Box0160_8,cap_relativeHlawka330Band1Box0160_9,cap_relativeHlawka330Band1Box0160_10]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0160_0 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3742418829475652115241166419593649414850559834437057358298817254608364052513893931056721490502471081834801219003898474389284602855221710768229350464963388693730836263411494099385270641016952128610613644660737502418780774523172058338523422506811648 (-1936741419455448882223497/449318750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_1 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3742759080540249055295811583350752733476798438226062930347868733244613156707313427836991666005694368320629909011835446310002367106025004684986612743343255737531794000675317160640080075176942112353465181176142847748825973917578829749764876431196416 (-484229362963399516472667/112329687500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_2 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3742860220774791202342180545430197728333329664808832827115524564038677019112530529424168645747526267165630723629739167957825833078099895290198965426352365614949474869600263349395368728377346329033585848972992392669775524651087423737420645999820931 (-1936969821128136703298499/449318750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_3 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3743129207435136375095920276324867829869660084317838193037110021654482224214326116380670810364075955248296232952588694338084145149001571577803554504753983942641946951279852188632170242726361562717781511161779845795137389774584199255876892909306116 (-1937109028847960159638257/449318750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_4 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3742852042038338387348111901356956091294394942960606902141510905485580731565790948967609879443723783372881043780126903006127316516018313921181314281591680205398271414375659980315589778840261507447554942567559776687851777837644819300092574812012800 (-96848278707060055715679/22465937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_5 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3742802422634062594972009512983526870413400539261513787088713227147157514348688574850795632678734071820100817171677804536849024053420693085561591677833170559512943852071871899561036625158745400407088544446216863416849893587767865174916021659828480 (-968469973066190967888999/224659375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_6 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3742628298897797780893261197782600427537650448625874816710642606563959338848738457492158262624397046790706724403945962266093016862279510619350153384481023692614762549751488799842410210565014160576274274144735465887025536783056335154015912460484864 (-1936849776590296085813367/449318750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_7 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3742702793121540066826414481622954258592748379946299590785073660696536338976426120554884449597921890996046006910864809324449541092975917353770364521750909410689637989705139819388938670284123304440474387352080051994401335405328486696154546996433026 (-242111043868175831946717/56164843750000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_8 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3742901921911928380913225288586827064436982476609807809708973833550090876024639082267884806409647970014258736020745272837746987667459714608152990569067061663541597227166246941183289567260025893526083601549255648902209927027372073351291951253901440 (-1936991408717331168314403/449318750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_9 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3742409270251836703799849534418772303604449266802498519224681543973960120844843589503869234988204231468610356520807175656031019581112857719557517699161776127879394358990091823347502471888092313356358727978609558028077606517861629658038032798675072 (-1936736437469894566862811/449318750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_10 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3742197170089622175140064139126425771537330592993355554335756333563645684721537572445976238933582991491270427625652137045694085016760271776397706172742072520784314103020198834515412566150403690182952444987651898324273519144986053037214602443440256 (-968313337176246754134261/224659375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_11 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3742134683501244724204288366934156911011117893191002665881967690478435353841765515326082290109569748110434441881478011475656835034399482140153688799052955249074435899402016886819833248047438231240327452994428575425603885889964970685727058551976064 (-1936594351530934473697641/449318750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_12 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3741808393591867479037572161650887158724047443061289712334614980618849834404824077597665383878534789665046526821379462173258893234495174630145409963410591342483538580727198468424214003834369903351802541343855172626745618312946255433520131582656777 (-1936425517439793613098891/449318750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_13 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3742565916497146333757297466228768417848675676209883958089121590955228028678594962407421703619257709170191944780026269222321163867198165255389771452437705492358125418043599064354029692387868139146154892587330419020545023925914262829466487713104135 (-1936817515406084309417229/449318750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0160_14 : ReplayLeaf 112 11 := (decodeReplayLeaf 16 3739037234515584326591335355799516416225625976565073989512130462849885677600052661547325281181439026473947859412099506986834452421846098616523586290283867612365355035582208283065008045752112800606782508886664796049347986811321443406836297634758786 (-967495693962094089738927/224659375000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0160 : ChartTree 112 11 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band1Box0160_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band1Box0160_1)
                  (.split 0 true
                    (.leaf leaf_relativeHlawka330Band1Box0160_2)
                    (.leaf leaf_relativeHlawka330Band1Box0160_3))))
              (.leaf leaf_relativeHlawka330Band1Box0160_4))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0160_5)
              (.leaf leaf_relativeHlawka330Band1Box0160_6)))
          (.leaf leaf_relativeHlawka330Band1Box0160_7))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0160_8)
            (.leaf leaf_relativeHlawka330Band1Box0160_9))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0160_10)
            (.leaf leaf_relativeHlawka330Band1Box0160_11))))
      (.leaf leaf_relativeHlawka330Band1Box0160_12))
    (.split 0 true
      (.leaf leaf_relativeHlawka330Band1Box0160_13)
      (.leaf leaf_relativeHlawka330Band1Box0160_14))

private def supportIndex_relativeHlawka330Band1Box0160 {n : ℕ} (start : ℕ) (h : start+n≤112)
    (j : Fin n) : Fin 112 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0160_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0160.support (supportIndex_relativeHlawka330Band1Box0160 0 (by decide) j)).witness).Valid supportGridRelative537d160n128 (537/377:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0160_through112 : ∀ j : Fin 48, ((model_relativeHlawka330Band1Box0160.support (supportIndex_relativeHlawka330Band1Box0160 64 (by decide) j)).witness).Valid supportGridRelative537d160n128 (537/377:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0160 : ∀ j, ((model_relativeHlawka330Band1Box0160.support j).witness).Valid supportGridRelative537d160n128 (537/377:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0160 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0160_through64 a
    rwa [hEq] at hValid
  by_cases ht112 : j.val<112
  · let a : Fin 48 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0160 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0160_through112 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0160_0_valid : leaf_relativeHlawka330Band1Box0160_0.Valid model_relativeHlawka330Band1Box0160 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0160_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_1_valid : leaf_relativeHlawka330Band1Box0160_1.Valid model_relativeHlawka330Band1Box0160 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0160_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_2_valid : leaf_relativeHlawka330Band1Box0160_2.Valid model_relativeHlawka330Band1Box0160 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0160_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_3_valid : leaf_relativeHlawka330Band1Box0160_3.Valid model_relativeHlawka330Band1Box0160 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0160_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_4_valid : leaf_relativeHlawka330Band1Box0160_4.Valid model_relativeHlawka330Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0160_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_5_valid : leaf_relativeHlawka330Band1Box0160_5.Valid model_relativeHlawka330Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0160_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_6_valid : leaf_relativeHlawka330Band1Box0160_6.Valid model_relativeHlawka330Band1Box0160 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0160_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_7_valid : leaf_relativeHlawka330Band1Box0160_7.Valid model_relativeHlawka330Band1Box0160 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0160_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_8_valid : leaf_relativeHlawka330Band1Box0160_8.Valid model_relativeHlawka330Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0160_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_9_valid : leaf_relativeHlawka330Band1Box0160_9.Valid model_relativeHlawka330Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0160_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_10_valid : leaf_relativeHlawka330Band1Box0160_10.Valid model_relativeHlawka330Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0160_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_11_valid : leaf_relativeHlawka330Band1Box0160_11.Valid model_relativeHlawka330Band1Box0160 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0160_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_12_valid : leaf_relativeHlawka330Band1Box0160_12.Valid model_relativeHlawka330Band1Box0160 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0160_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_13_valid : leaf_relativeHlawka330Band1Box0160_13.Valid model_relativeHlawka330Band1Box0160 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0160_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0160_14_valid : leaf_relativeHlawka330Band1Box0160_14.Valid model_relativeHlawka330Band1Box0160 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0160) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0160_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0160 : tree_relativeHlawka330Band1Box0160.Valid model_relativeHlawka330Band1Box0160 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0160_0_valid,⟨leaf_relativeHlawka330Band1Box0160_1_valid,⟨leaf_relativeHlawka330Band1Box0160_2_valid,leaf_relativeHlawka330Band1Box0160_3_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0160_4_valid⟩,⟨leaf_relativeHlawka330Band1Box0160_5_valid,leaf_relativeHlawka330Band1Box0160_6_valid⟩⟩,leaf_relativeHlawka330Band1Box0160_7_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0160_8_valid,leaf_relativeHlawka330Band1Box0160_9_valid⟩,⟨leaf_relativeHlawka330Band1Box0160_10_valid,leaf_relativeHlawka330Band1Box0160_11_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0160_12_valid⟩,⟨leaf_relativeHlawka330Band1Box0160_13_valid,leaf_relativeHlawka330Band1Box0160_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0160 (p : ℝ) (hpa : (1073/320 : ℝ)≤p) (hpb : p≤(537/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (547518619/449318750 : ℝ) (19626744243/8986375000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0160.orders model_relativeHlawka330Band1Box0160.signs := by
    simpa only [model_relativeHlawka330Band1Box0160,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0160.orders model_relativeHlawka330Band1Box0160.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0160.orders model_relativeHlawka330Band1Box0160.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0160.caps j).Valid (1073/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0160_0_valid
    · exact cap_relativeHlawka330Band1Box0160_1_valid
    · exact cap_relativeHlawka330Band1Box0160_2_valid
    · exact cap_relativeHlawka330Band1Box0160_3_valid
    · exact cap_relativeHlawka330Band1Box0160_4_valid
    · exact cap_relativeHlawka330Band1Box0160_5_valid
    · exact cap_relativeHlawka330Band1Box0160_6_valid
    · exact cap_relativeHlawka330Band1Box0160_7_valid
    · exact cap_relativeHlawka330Band1Box0160_8_valid
    · exact cap_relativeHlawka330Band1Box0160_9_valid
    · exact cap_relativeHlawka330Band1Box0160_10_valid
  have hExtra : model_relativeHlawka330Band1Box0160.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0160.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0160,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0160.signs i (model_relativeHlawka330Band1Box0160.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0160 p (1073/320 : ℝ) (537/160:ℚ) (537/377:ℚ) supportGridRelative537d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative537d160n128,support_relativeHlawka330Band1Box0160,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0160 valid_relativeHlawka330Band1Box0160
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1073/320 : ℝ)≤p) (hb : p≤(537/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (547518619/449318750 : ℝ) (19626744243/8986375000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0160 p ha hb X h he ht

#print axioms solution
