-- Prove2me | solution 1 for Hlawka330.b3r19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:07:42.919221+00:00
-- url     : https://prove2.me/submissions/11e040a3-2eb9-4d8b-983a-5e2e9c28cd17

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

def gridExponentsRelative277d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110024875499, 10110024875502), (10220396657283, 10220396657286), (10331113757990, 10331113757993),
  (10442174609604, 10442174609607), (10553577663072, 10553577663075), (10665321387936, 10665321387939), (10777404271967, 10777404271970),
  (10889824820823, 10889824820826), (11002581557699, 11002581557702), (11115673022997, 11115673023000), (11229097774005, 11229097774008),
  (11342854384579, 11342854384582), (11456941444833, 11456941444836), (11571357560846, 11571357560849), (11686101354364, 11686101354367),
  (11801171462517, 11801171462520), (11916566537544, 11916566537547), (12032285246518, 12032285246521), (12148326271088, 12148326271091),
  (12264688307213, 12264688307216), (12381370064920, 12381370064923), (12498370268053, 12498370268056), (12615687654034, 12615687654037),
  (12733320973632, 12733320973635), (12851268990733, 12851268990736), (12969530482118, 12969530482121), (13088104237247, 13088104237250),
  (13206989058042, 13206989058045), (13326183758683, 13326183758686), (13445687165407, 13445687165410), (13565498116305, 13565498116308),
  (13685615461133, 13685615461136), (13806038061117, 13806038061120), (13926764788775, 13926764788778), (14047794527730, 14047794527733),
  (14169126172537, 14169126172540), (14290758628507, 14290758628510), (14412690811539, 14412690811542), (14534921647957, 14534921647960),
  (14657450074341, 14657450074344), (14780275037375, 14780275037378), (14903395493691, 14903395493694), (15026810409711, 15026810409714),
  (15150518761507, 15150518761510), (15274519534649, 15274519534652), (15398811724064, 15398811724067), (15523394333899, 15523394333902),
  (15648266377379, 15648266377382), (15773426876678, 15773426876681), (15898874862786, 15898874862789), (16024609375378, 16024609375381),
  (16150629462692, 16150629462695), (16276934181404, 16276934181407), (16403522596503, 16403522596506), (16530393781181, 16530393781184),
  (16657546816707, 16657546816710), (16784980792319, 16784980792322), (16912694805113, 16912694805116), (17040687959926, 17040687959929),
  (17168959369238, 17168959369241), (17297508153060, 17297508153063), (17426333438832, 17426333438835), (17555434361322, 17555434361325),
  (17684810062527, 17684810062530), (17814459691573, 17814459691576), (17944382404623, 17944382404626), (18074577364777, 18074577364780),
  (18205043741985, 18205043741988), (18335780712955, 18335780712958), (18466787461062, 18466787461065), (18598063176260, 18598063176263),
  (18729607055002, 18729607055005), (18861418300147, 18861418300150), (18993496120886, 18993496120889), (19125839732652, 19125839732655),
  (19258448357048, 19258448357051), (19391321221763, 19391321221766), (19524457560498, 19524457560501), (19657856612889, 19657856612892),
  (19791517624431, 19791517624434), (19925439846408, 19925439846411), (20059622535821, 20059622535824), (20194064955312, 20194064955315),
  (20328766373102, 20328766373105), (20463726062918, 20463726062921), (20598943303927, 20598943303930), (20734417380669, 20734417380672),
  (20870147582996, 20870147582999), (21006133206002, 21006133206005), (21142373549965, 21142373549968), (21278867920285, 21278867920288),
  (21415615627421, 21415615627424), (21552615986832, 21552615986835), (21689868318919, 21689868318922), (21827371948967, 21827371948970),
  (21965126207089, 21965126207092), (22103130428168, 22103130428171), (22241383951802, 22241383951805), (22379886122253, 22379886122256),
  (22518636288390, 22518636288393), (22657633803639, 22657633803642), (22796878025929, 22796878025932), (22936368317645, 22936368317648),
  (23076104045573, 23076104045576), (23216084580855, 23216084580858), (23356309298937, 23356309298940), (23496777579524, 23496777579527),
  (23637488806532, 23637488806535), (23778442368041, 23778442368044), (23919637656251, 23919637656254), (24061074067435, 24061074067438),
  (24202751001895, 24202751001898), (24344667863920, 24344667863923), (24486824061745, 24486824061748), (24629219007500, 24629219007503),
  (24771852117180, 24771852117183), (24914722810594, 24914722810597), (25057830511332, 25057830511335), (25201174646720, 25201174646723),
  (25344754647782, 25344754647785), (25488569949203, 25488569949206), (25632619989291, 25632619989294), (25776904209934, 25776904209937),
  (25921422056572, 25921422056575), (26066172978152, 26066172978155), (26211156427097, 26211156427100), (26356371859268, 26356371859271),
  (26501818733930, 26501818733933)
]

def supportGridRelative277d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative277d80n128[i.val]!⟩

theorem supportGridValidRelative277d80n128 : supportGridRelative277d80n128.Valid (277/197:ℚ) (277/197:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (553/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2220733860551/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (15211392059/100000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12220733860551/10000000000000 : ℝ) ^ (553/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12220733860551/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(553/160:ℚ)) ⟨12220733860551, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13741873066451/10000000000000 : ℝ) ^ (553/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13741873066451/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(553/160:ℚ)) ⟨13741873066451, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (553/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(4795433807/3815700000:ℚ),(6722619783/3179750000:ℚ),(727283/1000000:ℚ),(2220733860551/10000000000000:ℚ),(15211392059/100000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0190_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005851/5000000000000:ℚ),(17501/10000000:ℚ),(957873/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0190_0_valid : cap_relativeHlawka330Band3Box0190_0.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0190_0) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0190_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001331/5000000000000:ℚ),(17501/10000000:ℚ),(17501/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0190_1_valid : cap_relativeHlawka330Band3Box0190_1.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0190_1) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0190_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000005851/5000000000000:ℚ),(957873/100000000:ℚ),(17501/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0190_2_valid : cap_relativeHlawka330Band3Box0190_2.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0190_2) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0190_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(499021420911/500000000000:ℚ),(1740737/100000000:ℚ),(43729/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0190_3_valid : cap_relativeHlawka330Band3Box0190_3.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0190_3) (p:=(553/160:ℚ)) (caps:=![⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0190_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990214208617/5000000000000:ℚ),(957361/100000000:ℚ),(1740737/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0190_4_valid : cap_relativeHlawka330Band3Box0190_4.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0190_4) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0190_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005851/5000000000000:ℚ),(957873/100000000:ℚ),(957873/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0190_5_valid : cap_relativeHlawka330Band3Box0190_5.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0190_5) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0190_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(62255493317/62500000000:ℚ),(869903/50000000:ℚ),(869903/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0190_6_valid : cap_relativeHlawka330Band3Box0190_6.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0190_6) (p:=(553/160:ℚ)) (caps:=![⟨(1512603943/2000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0190_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990214208617/5000000000000:ℚ),(1740737/100000000:ℚ),(957361/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0190_7_valid : cap_relativeHlawka330Band3Box0190_7.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0190_7) (p:=(553/160:ℚ)) (caps:=![⟨(1512603943/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83009950517/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0190 : ChartReplay 128 92 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative277d80n128 (by decide) (277/197:ℚ) 334227774094806076210950909388062412641741244149743841922502262556940350318611727156653787829483359765718192421327162103159762617833835330397570080152855468688293413758208394876857822746326851627815274999856552297134146737375207683978669189861737829877632003479684381868324140061800247135056412981094950458005471482889751718231794524033283501602880060953014852590333670016008296712019896839413093612044807211712490845074245925531026905833675508534592463502953875337429586395438952734740549160589138343127640200526934794977705068378654051484097808921985561720754918291294521103317771879592321617179664888527648929436848960377942126384667395736723506169407960939453017914919228845938751482935891558499871794640574812935610292481941800043981713991156411381627467555046342668312928475407837041032555422320565119037607034717883972679716786687285501011077950115567561758949157203528907807847474910911740759962904339958572182125492257820302613832763982957803670268672785436951305468266041877839981211030699923025137360075344378788242508707081806134119535986642207351453849342943118192866270009875612392117617695482870975396670947390363322570179745018290768778920731606405689762039072430212837290406386317000744698198469807877874951727403804565704695748383023995510064550158864608846383968273288730519671498637595670738508686771154268444215926908900712581679063014278689100240062845679887319363940296760422696792169762008300638189094053109458129755469896773560316011411220129005497041210610668037549685812683769006709260158715344669750367279865239450224313248341372504902143383561205007437893500653584612497908837074088415457295904998133134915091118210495379611487987436780573672960940498793139862089187442140621138093314924015440942931743757153268598862980332327884663167512725098130768220308705703567255367380780670462358925736423159881773149717785385912319144911079983624992965238372708177059312540686891881666370596693709196498325030067670054472315502194174276209856021216896804742892609167773083119478344026085246696203732068402026279213479200843919561315383045552025951118972235592765792250505560848614340396865922430306494784416004376733578171309660082171590852684109379004734923016307690145072620192743010840593328354458190841990753964044653214302187417252075313828058846289832723561919710042170223336814098068151726944499908452715173580618937545137757836489612587605265805676252348 j.val
  caps := ![cap_relativeHlawka330Band3Box0190_0,cap_relativeHlawka330Band3Box0190_1,cap_relativeHlawka330Band3Box0190_2,cap_relativeHlawka330Band3Box0190_3,cap_relativeHlawka330Band3Box0190_4,cap_relativeHlawka330Band3Box0190_5,cap_relativeHlawka330Band3Box0190_6,cap_relativeHlawka330Band3Box0190_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0190_0 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3942247318581421393850899078396100207306825257823617639855324647117929678713595550378768861970554030292109295293359638030984500272014076267319707852688483809645611779735344112283475861357274548060546717913640024433217192582727978475518844307026049 (-2887563535811745595045137/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0190_1 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3941125008402187266544786735716837706451231101833434401070849572294843245176075408979423474140974185568868159262979550289212529120483795817719371696395558965465416768636964958905294091703740749077152864141301595121684230452212325794722042218229889 (-721685358726153918676197/158987500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0190_2 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3940825156128158751702317099675425136283522481541975937606786265049073121707943764634578360937703238745378820622958890990990651728842627768575794626673460435236779606263464534955249022248958194896025865812988014339165124937204512384407599957659777 (-2886521810349826674799929/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0190_3 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3930731188811073344389676538702365646032504120165496319226612927981846965940233570042350011863838120288652322663586669450307679378126142674726648454166302571893591057298855799390722748856010937451959861919823937346912440562597859989359614124716161 (-2879128327646133786926991/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0190_4 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3940922415369925861983881333149168248232358684892497767744786376269157041735631782986188606763205650053795394968743330224805716356584538377662036047744224582111707634294565411838419203222049591915572439789637557450648065692088061756765872874582145 (-2886593050820275174880139/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0190_5 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3941795795025976227831476791646119417646530521580190515300613683437629044582240860599215579723429872925315241578994087950337981580425622210233226189672756844165474337329154111613769341784404399479827506454745513702602216738644804203478051582251267 (-288723278509132342972521/63595000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0190_6 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3940869774521610405100138787096468055335743888270288649287722156780286316772173641096117928686508561948668410939968922365645951936428215874705964655408894968003491400018532141762710673968325002311947056437860020899733833855811271778629632554045699 (-2886554490499635119084439/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0190_7 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3940677365839517557749294692498025414750043143994842157561210583951139313963198438817314314673536826576467134205500665685450792165475495678532021569393177032710446108516481487867868567564150316008776670178229278965966188422395884631538425308516611 (-144320677008467319800229/31797500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0190_8 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3941527928383680352842048366258745315611847204560499331550717677010566002457543333776444128606117301491533108046386338902272954819862543682651050023196155425737166641894390750203399620452748524882732168857447786020613458705257522761600700687716614 (-1443518276058870844239999/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0190_9 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3942155346866724115053457918208395079165065008537435972990094743723682409351943856775086195862861345989177440211615617634977693190223172444272514843328439446860880815527196632985511112342766440781894772579352795899323123283653805621248810519236870 (-2887496094064719713760969/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0190_10 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3938113540337006727338500398754647879572964727135528521877054977187990083621576574963066123175654189307573373566776558821591208451271874308744209424733476746866608238307724228830669136994466274211492296196765016590555188201982967865709431063187719 (-576907126680145085611713/127190000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0190_11 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3942021934484203896875195788001751531561053961475235550006483396649216512134129382834598938415710347828413907796807690378121489833608042014626193443729686517094572909934493497705181200535819775323700527483443340681075167990642441486940824050995463 (-577479671704445225761713/127190000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0190_12 : ReplayLeaf 92 8 := (decodeReplayLeaf 16 3935684976549144666824310628816502880918712259833369356857973343832566037940636788640972283975087119401105549361030737840313400522376463802046786394793435834220684561224915870280880920781004662326357993495723057290963345739655323918222947480113415 (-2882756797239513532966713/635950000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0190 : ChartTree 92 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band3Box0190_0)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0190_1)
            (.leaf leaf_relativeHlawka330Band3Box0190_2)))
        (.leaf leaf_relativeHlawka330Band3Box0190_3))
      (.leaf leaf_relativeHlawka330Band3Box0190_4))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0190_5)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0190_6)
              (.leaf leaf_relativeHlawka330Band3Box0190_7)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0190_8)
            (.leaf leaf_relativeHlawka330Band3Box0190_9)))
        (.leaf leaf_relativeHlawka330Band3Box0190_10))
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band3Box0190_11)
        (.leaf leaf_relativeHlawka330Band3Box0190_12)))

private def supportIndex_relativeHlawka330Band3Box0190 {n : ℕ} (start : ℕ) (h : start+n≤92)
    (j : Fin n) : Fin 92 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0190_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0190.support (supportIndex_relativeHlawka330Band3Box0190 0 (by decide) j)).witness).Valid supportGridRelative277d80n128 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0190_through92 : ∀ j : Fin 28, ((model_relativeHlawka330Band3Box0190.support (supportIndex_relativeHlawka330Band3Box0190 64 (by decide) j)).witness).Valid supportGridRelative277d80n128 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0190 : ∀ j, ((model_relativeHlawka330Band3Box0190.support j).witness).Valid supportGridRelative277d80n128 (277/197:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0190 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0190_through64 a
    rwa [hEq] at hValid
  by_cases ht92 : j.val<92
  · let a : Fin 28 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0190 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0190_through92 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0190_0_valid : leaf_relativeHlawka330Band3Box0190_0.Valid model_relativeHlawka330Band3Box0190 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0190_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0190_1_valid : leaf_relativeHlawka330Band3Box0190_1.Valid model_relativeHlawka330Band3Box0190 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0190_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0190_2_valid : leaf_relativeHlawka330Band3Box0190_2.Valid model_relativeHlawka330Band3Box0190 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0190_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0190_3_valid : leaf_relativeHlawka330Band3Box0190_3.Valid model_relativeHlawka330Band3Box0190 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0190_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0190_4_valid : leaf_relativeHlawka330Band3Box0190_4.Valid model_relativeHlawka330Band3Box0190 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0190_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0190_5_valid : leaf_relativeHlawka330Band3Box0190_5.Valid model_relativeHlawka330Band3Box0190 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0190_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0190_6_valid : leaf_relativeHlawka330Band3Box0190_6.Valid model_relativeHlawka330Band3Box0190 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0190_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0190_7_valid : leaf_relativeHlawka330Band3Box0190_7.Valid model_relativeHlawka330Band3Box0190 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0190_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0190_8_valid : leaf_relativeHlawka330Band3Box0190_8.Valid model_relativeHlawka330Band3Box0190 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0190_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0190_9_valid : leaf_relativeHlawka330Band3Box0190_9.Valid model_relativeHlawka330Band3Box0190 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0190_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0190_10_valid : leaf_relativeHlawka330Band3Box0190_10.Valid model_relativeHlawka330Band3Box0190 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0190_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0190_11_valid : leaf_relativeHlawka330Band3Box0190_11.Valid model_relativeHlawka330Band3Box0190 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0190_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0190_12_valid : leaf_relativeHlawka330Band3Box0190_12.Valid model_relativeHlawka330Band3Box0190 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0190) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0190_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0190 : tree_relativeHlawka330Band3Box0190.Valid model_relativeHlawka330Band3Box0190 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0190_0_valid,⟨leaf_relativeHlawka330Band3Box0190_1_valid,leaf_relativeHlawka330Band3Box0190_2_valid⟩⟩,leaf_relativeHlawka330Band3Box0190_3_valid⟩,leaf_relativeHlawka330Band3Box0190_4_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0190_5_valid,⟨leaf_relativeHlawka330Band3Box0190_6_valid,leaf_relativeHlawka330Band3Box0190_7_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0190_8_valid,leaf_relativeHlawka330Band3Box0190_9_valid⟩⟩,leaf_relativeHlawka330Band3Box0190_10_valid⟩,⟨leaf_relativeHlawka330Band3Box0190_11_valid,leaf_relativeHlawka330Band3Box0190_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0190 (p : ℝ) (hpa : (553/160 : ℝ)≤p) (hpb : p≤(277/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (4795433807/3815700000 : ℝ) (6722619783/3179750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0190.orders model_relativeHlawka330Band3Box0190.signs := by
    simpa only [model_relativeHlawka330Band3Box0190,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0190.orders model_relativeHlawka330Band3Box0190.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0190.orders model_relativeHlawka330Band3Box0190.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0190.caps j).Valid (553/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0190_0_valid
    · exact cap_relativeHlawka330Band3Box0190_1_valid
    · exact cap_relativeHlawka330Band3Box0190_2_valid
    · exact cap_relativeHlawka330Band3Box0190_3_valid
    · exact cap_relativeHlawka330Band3Box0190_4_valid
    · exact cap_relativeHlawka330Band3Box0190_5_valid
    · exact cap_relativeHlawka330Band3Box0190_6_valid
    · exact cap_relativeHlawka330Band3Box0190_7_valid
  have hExtra : model_relativeHlawka330Band3Box0190.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0190.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0190,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0190.signs i (model_relativeHlawka330Band3Box0190.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0190 p (553/160 : ℝ) (277/80:ℚ) (277/197:ℚ) supportGridRelative277d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative277d80n128,support_relativeHlawka330Band3Box0190,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0190 valid_relativeHlawka330Band3Box0190
private def cap_relativeHlawka330Band3Box0191_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(499021420911/500000000000:ℚ),(43729/25000000:ℚ),(1740737/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0191_4_valid : cap_relativeHlawka330Band3Box0191_4.Valid (553/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0191_4) (p:=(553/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(1512603943/2000000000000:ℚ)⟩,⟨(1512603943/2000000000000:ℚ),(83009950517/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0191 : ChartReplay 128 97 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative277d80n128 (by decide) (277/197:ℚ) 420143549139130271581469563518990503008534174179421204797081536462023841522346812948122657793079462059392838714617648577253180725730386854216647888031567162415252092689016192879404294724376310730029133252038328295306279750173209659700785506436788959368161194801612217379564033328895241089624333127254243520426359804759080019868468150160347032383490983618966933911635153330893951080839995979735077942026074728526424789273880088345304418305242491701830006122774453604714158353853825790467899486760258218507758429282743515404773347623791935557924297863684800727438930120849660020113726851839191683963001239014292475361677953569592909963538005757547718346578996400802849237201886380356743515624849377958287020679736384186091075888727343753194014548020040407722228824558442749450048256714242816581587065082968072486634943094223208087869215217585725715678089956559297422407851368221191146764709236963021351245815167998785089272312262260629985984825867045816705451865558068757032154430488671184455539304965557589636797847788708095968020364554670951047036590895082375024434946150286435736175388381092678194516233432199336953635537616668644638567361498770157915348876063275570597657152620276321697153810204617167961124685014559354027736516080727437963423753831782334181896233862898295227626004728856272493648464719678275923282758309271263791096429548552794800570803743689611843303993115537401241255132106985458449530225121888476898253868787316427147793390787064077735979150376690523402618332503458331144676074248806298655945352402934634407048950140847674882555234899386919172921558985355296927313815878643815856671965731030016870122992017655420179564747155115433376873646574595559487500737517452403175844743785457970505845046426485802749198777354860441194611248699702977062394769064924948558703301198219305114480773894690086580210250066980105769431846144739591359842218121508923554213616356958045699656683458591551368445423130661552521792372715782482491679611527916005899088958183061669115749150380737216010912080624069843908968096211047325363497097093565363188415802153671397337317012899543736524983323831514172402095416441786383193633469434977254871942545545977356507070403974661369917377938817929225843243889551858971705639039325815276038317573018417459681628067738594054452934284146630244529505778635838692128952510996890118136397751250485184702370077503938565534162651069213483095773465764658220738283990219769541453501747058715620787981951715112343666710417563589049320084509708585321138896476489653899022615788984 j.val
  caps := ![cap_relativeHlawka330Band3Box0190_5,cap_relativeHlawka330Band3Box0190_0,cap_relativeHlawka330Band3Box0190_1,cap_relativeHlawka330Band3Box0190_3,cap_relativeHlawka330Band3Box0191_4,cap_relativeHlawka330Band3Box0190_6,cap_relativeHlawka330Band3Box0190_7,cap_relativeHlawka330Band3Box0190_2,cap_relativeHlawka330Band3Box0190_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0191_0 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3942220125585062316198297182054420115519982670914785807483136327114852444824728596105458685212571050844455983269004119547833731201889087647634316534964610105710121876339865465418666831632434900687291907261162821687631109404573127282738289398124800 (-1443771771077888115075139/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0191_1 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3941331560568018568820454250490505905487462529105630968532933267522545971133074828268618096577831940445664746685329426749110919104782456487314933210075266060098781739050220191172004546144363922373673880263429524620908722657973084242313131085664514 (-721723175551374843382377/158987500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0191_2 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3936570259652834187657898295834414458694735100057853522367135850486973952595039702353498153265969269514249429646433609227050486433536923636298788206342718688860166108359469029491007006306170298395709241337195217167293607269229047269213508223811714 (-144170262082015567159229/31797500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0191_3 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3941964735422897017496813174547993619161927892105165814843038012482855224549332286997771767099250009249622137969685448246940431201439348391510674067370233078465501802177157562731276633611826711454599223537931755333642317056047044238318828401332482 (-288735650517813673973979/63595000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0191_4 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3938003570192726788683398135243768859598196736566665630462547228130273011673416237607433885753308575730131416186298235690158915166584178765234599096504225805537284132366214826392304514338244208799205857470207050853342198626862961026829512211996802 (-288445509569299075673937/63595000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0191_5 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3940897384268871586744406275276895882969221551721094800697424086186794216744293204739304627109825845589070385871140177915113949587968728047579156985110729416171912247739782169289124474687973165695317427711384745684395950578424142459417555216240897 (-1443287352588080041568019/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0191_6 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3941385894466873942882240226125930089361116122780789332230317133332027307796529035593515653519435374361239624435333860854689652063379467441583023947455634627635275833097731097320478477099898822890003836271008299634042081009953415201623078641996033 (-2886932523283422192630969/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0191_7 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3941241073528409580324750910306707799383760913124630931944640825335632534507318619466570257579006103106095479729984347318086996818867777646099038981766051102257712997511246309839436779512820210887319359569416670917542331621599933527147062636753024 (-1443413217630557518420821/317975000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0191_8 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3940349799630502917343419003380357968581889640307245744237059578420447084537371770456521568749635809810977944519369985052620359717810430436710106613239889931820327972802244877609827373500786554471752281630927897234975274433957977749182729811918976 (-2886173637222234818917753/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0191_9 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3940393949179189132849896805881789954626767163213493588345570668714706410540134686562399994973905177048439851887947586125162371896631430691381989443646747762509590744709006232922769811900132448775824740982457295108360025045469472164793086566076673 (-2886205990088295360784719/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0191_10 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3941101670351672471807867772164784593290328307654426167078653598054391234949392459834123396794572421406704809713398012674370879951363588781942499564677879433180982382846607527209613209952284320264515832198149843849617773387279044693382682606178561 (-2886724368487417881854929/635950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0191_11 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3941655245784258657057685101276436277787576361672882142014629972137775053579458964484568758542829889757338518755912930350757363473937097207994041005814919268583741365031210402977058881758514685610318391113894455147964747556579213015682735601488129 (-72178246109398996055401/15898750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0191_12 : ReplayLeaf 97 9 := (decodeReplayLeaf 16 3942245469249293620699766400475569110130005543843711062667383029129766080530253768616857897309242984432720193043511210699340437996217501982746111997625254897144731792911151965885830463048901818472015065161750084754009744193606007055263220586729600 (-2887562204761446591755139/635950000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0191 : ChartTree 97 9 :=
  .split 2 false
    (.leaf leaf_relativeHlawka330Band3Box0191_0)
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0191_1)
              (.leaf leaf_relativeHlawka330Band3Box0191_2))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0191_3)
              (.leaf leaf_relativeHlawka330Band3Box0191_4)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0191_5)
            (.leaf leaf_relativeHlawka330Band3Box0191_6)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band3Box0191_7)
          (.leaf leaf_relativeHlawka330Band3Box0191_8)))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0191_9)
            (.leaf leaf_relativeHlawka330Band3Box0191_10))
          (.leaf leaf_relativeHlawka330Band3Box0191_11))
        (.leaf leaf_relativeHlawka330Band3Box0191_12)))

private def supportIndex_relativeHlawka330Band3Box0191 {n : ℕ} (start : ℕ) (h : start+n≤97)
    (j : Fin n) : Fin 97 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0191_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0191.support (supportIndex_relativeHlawka330Band3Box0191 0 (by decide) j)).witness).Valid supportGridRelative277d80n128 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0191_through97 : ∀ j : Fin 33, ((model_relativeHlawka330Band3Box0191.support (supportIndex_relativeHlawka330Band3Box0191 64 (by decide) j)).witness).Valid supportGridRelative277d80n128 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0191 : ∀ j, ((model_relativeHlawka330Band3Box0191.support j).witness).Valid supportGridRelative277d80n128 (277/197:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0191 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0191_through64 a
    rwa [hEq] at hValid
  by_cases ht97 : j.val<97
  · let a : Fin 33 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0191 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0191_through97 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0191_0_valid : leaf_relativeHlawka330Band3Box0191_0.Valid model_relativeHlawka330Band3Box0191 ((tailRatioRanges (1/4:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 false false) leaf_relativeHlawka330Band3Box0191_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0191_1_valid : leaf_relativeHlawka330Band3Box0191_1.Valid model_relativeHlawka330Band3Box0191 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0191_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0191_2_valid : leaf_relativeHlawka330Band3Box0191_2.Valid model_relativeHlawka330Band3Box0191 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0191_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0191_3_valid : leaf_relativeHlawka330Band3Box0191_3.Valid model_relativeHlawka330Band3Box0191 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0191_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0191_4_valid : leaf_relativeHlawka330Band3Box0191_4.Valid model_relativeHlawka330Band3Box0191 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band3Box0191_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0191_5_valid : leaf_relativeHlawka330Band3Box0191_5.Valid model_relativeHlawka330Band3Box0191 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0191_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0191_6_valid : leaf_relativeHlawka330Band3Box0191_6.Valid model_relativeHlawka330Band3Box0191 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0191_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0191_7_valid : leaf_relativeHlawka330Band3Box0191_7.Valid model_relativeHlawka330Band3Box0191 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0191_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0191_8_valid : leaf_relativeHlawka330Band3Box0191_8.Valid model_relativeHlawka330Band3Box0191 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0191_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0191_9_valid : leaf_relativeHlawka330Band3Box0191_9.Valid model_relativeHlawka330Band3Box0191 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0191_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0191_10_valid : leaf_relativeHlawka330Band3Box0191_10.Valid model_relativeHlawka330Band3Box0191 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0191_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0191_11_valid : leaf_relativeHlawka330Band3Box0191_11.Valid model_relativeHlawka330Band3Box0191 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0191_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0191_12_valid : leaf_relativeHlawka330Band3Box0191_12.Valid model_relativeHlawka330Band3Box0191 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0191) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0191_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0191 : tree_relativeHlawka330Band3Box0191.Valid model_relativeHlawka330Band3Box0191 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0191_0_valid,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0191_1_valid,leaf_relativeHlawka330Band3Box0191_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0191_3_valid,leaf_relativeHlawka330Band3Box0191_4_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0191_5_valid,leaf_relativeHlawka330Band3Box0191_6_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0191_7_valid,leaf_relativeHlawka330Band3Box0191_8_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0191_9_valid,leaf_relativeHlawka330Band3Box0191_10_valid⟩,leaf_relativeHlawka330Band3Box0191_11_valid⟩,leaf_relativeHlawka330Band3Box0191_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0191 (p : ℝ) (hpa : (553/160 : ℝ)≤p) (hpb : p≤(277/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (4795433807/3815700000 : ℝ) (6722619783/3179750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0191.orders model_relativeHlawka330Band3Box0191.signs := by
    simpa only [model_relativeHlawka330Band3Box0191,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0191.orders model_relativeHlawka330Band3Box0191.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0191.orders model_relativeHlawka330Band3Box0191.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0191.caps j).Valid (553/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0190_5_valid
    · exact cap_relativeHlawka330Band3Box0190_0_valid
    · exact cap_relativeHlawka330Band3Box0190_1_valid
    · exact cap_relativeHlawka330Band3Box0190_3_valid
    · exact cap_relativeHlawka330Band3Box0191_4_valid
    · exact cap_relativeHlawka330Band3Box0190_6_valid
    · exact cap_relativeHlawka330Band3Box0190_7_valid
    · exact cap_relativeHlawka330Band3Box0190_2_valid
    · exact cap_relativeHlawka330Band3Box0190_4_valid
  have hExtra : model_relativeHlawka330Band3Box0191.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0191.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0191,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0191.signs i (model_relativeHlawka330Band3Box0191.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0191 p (553/160 : ℝ) (277/80:ℚ) (277/197:ℚ) supportGridRelative277d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative277d80n128,support_relativeHlawka330Band3Box0191,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0191 valid_relativeHlawka330Band3Box0191
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (553/160 : ℝ)≤p) (hb : p≤(277/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (4795433807/3815700000 : ℝ) (6722619783/3179750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0190 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0191 p ha hb X h he ht

#print axioms solution
