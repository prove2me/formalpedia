-- Prove2me | solution 1 for Hlawka330.b3r91
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:19:32.173974+00:00
-- url     : https://prove2.me/submissions/2124ede9-4a2b-4edc-9223-4195272a9922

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

def gridExponentsRelative1119d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219510792207, 10219510792210), (10440378329054, 10440378329057), (10662590248365, 10662590248368),
  (10886134484010, 10886134484013), (11110999254549, 11110999254552), (11337173052475, 11337173052478), (11564644634010, 11564644634013),
  (11793403009421, 11793403009424), (12023437433822, 12023437433825), (12254737398426, 12254737398429), (12487292622232, 12487292622235),
  (12721093044106, 12721093044109), (12956128815241, 12956128815244), (13192390291964, 13192390291967), (13429868028891, 13429868028894),
  (13668552772375, 13668552772378), (13908435454265, 13908435454268), (14149507185937, 14149507185940), (14391759252586, 14391759252589),
  (14635183107771, 14635183107774), (14879770368189, 14879770368192), (15125512808676, 15125512808679), (15372402357415, 15372402357418),
  (15620431091342, 15620431091345), (15869591231740, 15869591231743), (16119875140019, 16119875140022), (16371275313651, 16371275313654),
  (16623784382281, 16623784382284), (16877395103981, 16877395103984), (17132100361653, 17132100361656), (17387893159568, 17387893159571),
  (17644766620040, 17644766620043), (17902713980220, 17902713980223), (18161728589014, 18161728589017), (18421803904111, 18421803904114),
  (18682933489122, 18682933489125), (18945111010819, 18945111010822), (19208330236476, 19208330236479), (19472585031302, 19472585031305),
  (19737869355964, 19737869355967), (20004177264196, 20004177264199), (20271502900492, 20271502900495), (20539840497873, 20539840497876),
  (20809184375735, 20809184375738), (21079528937766, 21079528937769), (21350868669928, 21350868669931), (21623198138513, 21623198138516),
  (21896511988259, 21896511988262), (22170804940522, 22170804940525), (22446071791511, 22446071791514), (22722307410582, 22722307410585),
  (22999506738577, 22999506738580), (23277664786223, 23277664786226), (23556776632572, 23556776632575), (23836837423497, 23836837423500),
  (24117842370229, 24117842370232), (24399786747938, 24399786747941), (24682665894357, 24682665894360), (24966475208448, 24966475208451),
  (25251210149102, 25251210149105), (25536866233887, 25536866233890), (25823439037821, 25823439037824), (26110924192184, 26110924192187),
  (26399317383368, 26399317383371)
]

def supportGridRelative1119d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1119d320n64[i.val]!⟩

theorem supportGridValidRelative1119d320n64 : supportGridRelative1119d320n64.Valid (1119/799:ℚ) (1119/799:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (559/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (219445601851/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (750306466621/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1219445601851/1000000000000 : ℝ) ^ (559/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1219445601851/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(559/160:ℚ)) ⟨1219445601851, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (1711883618969/1250000000000 : ℝ) ^ (559/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1711883618969/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(559/160:ℚ)) ⟨1711883618969, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (559/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(113929547/89700000:ℚ),(6741657249/3214250000:ℚ),(727283/1000000:ℚ),(219445601851/1000000000000:ℚ),(750306466621/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0910_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(160147/100000000:ℚ),(160147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0910_0_valid : cap_relativeHlawka330Band3Box0910_0.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0910_0) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0910_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(409819/25000000:ℚ),(160067/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0910_1_valid : cap_relativeHlawka330Band3Box0910_1.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0910_1) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0910_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(160067/100000000:ℚ),(409819/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0910_2_valid : cap_relativeHlawka330Band3Box0910_2.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0910_2) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0910_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(7029/781250:ℚ),(160147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0910_3_valid : cap_relativeHlawka330Band3Box0910_3.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0910_3) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0910_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(160147/100000000:ℚ),(7029/781250:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0910_4_valid : cap_relativeHlawka330Band3Box0910_4.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0910_4) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0910_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(179853/20000000:ℚ),(409819/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0910_5_valid : cap_relativeHlawka330Band3Box0910_5.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0910_5) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0910_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2495377723617/2500000000000:ℚ),(409819/25000000:ℚ),(179853/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0910_6_valid : cap_relativeHlawka330Band3Box0910_6.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0910_6) (p:=(559/160:ℚ)) (caps:=![⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0910_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7029/781250:ℚ),(7029/781250:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0910_7_valid : cap_relativeHlawka330Band3Box0910_7.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0910_7) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(19701210621/2500000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19701210621/2500000000000:ℚ),(19701210621/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0910 : ChartReplay 64 51 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1119d320n64 (by decide) (1119/799:ℚ) 550818761352924732141141583666433392451359070106209601887269248955734064915917586798361181976763186171352241509700320173026668398976115057785490002446630992499638717104505014665425574330600857315407389661679609740137620970435568032187174032736011879912674491227792583840880770620209429101108685527628268078100159031397878451374911024424831201114565186901035771776332093221742880960588462164975930920967318135472802402667808276364693630677557714213891771440409164899990640956912484037643543238635491783475587474357491298589255012988504820882971543296478673153955759313950954157130732936673322013646982408770015473975952414640613259481285135097910577563481350884948870620144377438537722377908384013738147406192737158012814419456837355612491239076295233715075677085933813159380646148779667450050563558056798418319909252662173585236519996205476983386735019664348347770360142916793392215433606778567452696736118349780642396970016668373001750201496424477895185452027869487499483913280493674021647945818703486769039704655027982699541408988278186806633337122759596646407986181460361169117714704152402268330420978559647779437850012137172319632602261268493555141961655931122472680820047346176591962260815007037567044387365131114212781237939985605846275954830073678560330088124031861933764828714748260317550138055369506081264414091 j.val
  caps := ![cap_relativeHlawka330Band3Box0910_0,cap_relativeHlawka330Band3Box0910_1,cap_relativeHlawka330Band3Box0910_2,cap_relativeHlawka330Band3Box0910_3,cap_relativeHlawka330Band3Box0910_4,cap_relativeHlawka330Band3Box0910_5,cap_relativeHlawka330Band3Box0910_6,cap_relativeHlawka330Band3Box0910_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0910_0 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4011738968683208626209406485269384179294190174121643572567101860073027412499202078337580744358438145922501862976495687700970139874019109864867958254284293746667604967609155777386126246613429000836350061416293423579489151394466092464200687443173632 (-34538905225727500810807/7475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0910_1 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4007881652568444561768310803363854877604872410074659848474716134478775546232370548372515558981033887175858713972019879281987714811564382102343283542375821334617833906355477092390410368309784530705503544237940578225282199822512627228096337593164032 (-69011390665214289910807/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0910_2 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4005700196018569545681461981998878947308591872173963938123913894188463253476781421145517825746462484645492930654688160936229430871782533189309556292115512855915695779735650449321373598541028671413330204940363283925666119664379867131660687850004736 (-68973828281924433729193/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0910_3 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4011566485903620644102653094572206249293822446295685659711837681995893347486458130992185300406634051941007017064385714949968290496964220765809129276565380179780844709038651018219184799112120868439921705760732975624578507459891053285203708658159746 (-86343550603245987118079/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0910_4 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4010647914821628904636077651798288794535234725651500019220081123149030738422059149312992873227337137235373112474940700488151490713953256530266691554754306473096549046195457138446244930299350969334017297705378280694977544935198240214863348527456516 (-276236091320652621/59800000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0910_5 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4011202766553852038878267683131733239119057503524457874099215066536262729374062166312574194616260952564278292489366045383687385980483235233819579035250711267230479132194644989499851820101904230842931390260913380466861102201383298403787034360209668 (-345342881108082142501537/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0910_6 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4011599122708637901161865763975368122198643402615467501414267472670841881254398602205078483201436771701859918105776464250364969053652392230830354525267948551352302039125105642676622901132338602411758831984182809906414488274954843164141505732636800 (-69075401826174121824193/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0910_7 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4007321018417455368659187248260047523598427242707705740701634256946892210912190709248047758907503421301361017456586449841223392184688263504998227258384233876663243134839889981991735743162272059720491124341281440402929724591340027478873212835381376 (-345008688747948276809403/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0910_8 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4009316213361043340000946172867320963799401545541717059241909252537703117147768667638288241288376679474209530349474181638241756506155654740127282564015130031302358015050891942349676601699362454328291044322249562021138221325608831299778967049527558 (-13807218552969249729/2990000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0910_9 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4010119891428725210544647061163551137696102468233518380839302878317647968481111001939996942567184979290743801845439581211606456534942416234941878747276648788809158693776246121846494054278361426286261084122153299829060113467775907273587781003591808 (-86312413468462462705579/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0910_10 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 4011427707853236549423447232633562321015807310039033175506061841255988901156322824367834672001658810783330222855214633060927872513472622519128525297363066198598970253342411309039597113118117797976111555383132925474222134967954861925921231166206080 (-345362253676465435804221/74750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0910 : ChartTree 51 8 :=
  .split 0 false
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0910_0)
              (.leaf leaf_relativeHlawka330Band3Box0910_1))
            (.leaf leaf_relativeHlawka330Band3Box0910_2))
          (.leaf leaf_relativeHlawka330Band3Box0910_3))
        (.leaf leaf_relativeHlawka330Band3Box0910_4))
      (.leaf leaf_relativeHlawka330Band3Box0910_5))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0910_6)
            (.leaf leaf_relativeHlawka330Band3Box0910_7))
          (.leaf leaf_relativeHlawka330Band3Box0910_8))
        (.leaf leaf_relativeHlawka330Band3Box0910_9))
      (.leaf leaf_relativeHlawka330Band3Box0910_10))

private theorem support_relativeHlawka330Band3Box0910 : ∀ j, ((model_relativeHlawka330Band3Box0910.support j).witness).Valid supportGridRelative1119d320n64 (1119/799:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0910_0_valid : leaf_relativeHlawka330Band3Box0910_0.Valid model_relativeHlawka330Band3Box0910 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0910) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0910_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0910_1_valid : leaf_relativeHlawka330Band3Box0910_1.Valid model_relativeHlawka330Band3Box0910 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0910) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0910_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0910_2_valid : leaf_relativeHlawka330Band3Box0910_2.Valid model_relativeHlawka330Band3Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0910_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0910_3_valid : leaf_relativeHlawka330Band3Box0910_3.Valid model_relativeHlawka330Band3Box0910 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0910) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0910_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0910_4_valid : leaf_relativeHlawka330Band3Box0910_4.Valid model_relativeHlawka330Band3Box0910 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0910) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0910_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0910_5_valid : leaf_relativeHlawka330Band3Box0910_5.Valid model_relativeHlawka330Band3Box0910 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0910) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0910_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0910_6_valid : leaf_relativeHlawka330Band3Box0910_6.Valid model_relativeHlawka330Band3Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0910_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0910_7_valid : leaf_relativeHlawka330Band3Box0910_7.Valid model_relativeHlawka330Band3Box0910 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0910) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0910_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0910_8_valid : leaf_relativeHlawka330Band3Box0910_8.Valid model_relativeHlawka330Band3Box0910 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0910) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0910_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0910_9_valid : leaf_relativeHlawka330Band3Box0910_9.Valid model_relativeHlawka330Band3Box0910 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0910) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0910_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0910_10_valid : leaf_relativeHlawka330Band3Box0910_10.Valid model_relativeHlawka330Band3Box0910 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0910) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0910_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0910 : tree_relativeHlawka330Band3Box0910.Valid model_relativeHlawka330Band3Box0910 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0910_0_valid,leaf_relativeHlawka330Band3Box0910_1_valid⟩,leaf_relativeHlawka330Band3Box0910_2_valid⟩,leaf_relativeHlawka330Band3Box0910_3_valid⟩,leaf_relativeHlawka330Band3Box0910_4_valid⟩,leaf_relativeHlawka330Band3Box0910_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0910_6_valid,leaf_relativeHlawka330Band3Box0910_7_valid⟩,leaf_relativeHlawka330Band3Box0910_8_valid⟩,leaf_relativeHlawka330Band3Box0910_9_valid⟩,leaf_relativeHlawka330Band3Box0910_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0910 (p : ℝ) (hpa : (559/160 : ℝ)≤p) (hpb : p≤(1119/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (113929547/89700000 : ℝ) (6741657249/3214250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0910.orders model_relativeHlawka330Band3Box0910.signs := by
    simpa only [model_relativeHlawka330Band3Box0910,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0910.orders model_relativeHlawka330Band3Box0910.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0910.orders model_relativeHlawka330Band3Box0910.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0910.caps j).Valid (559/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0910_0_valid
    · exact cap_relativeHlawka330Band3Box0910_1_valid
    · exact cap_relativeHlawka330Band3Box0910_2_valid
    · exact cap_relativeHlawka330Band3Box0910_3_valid
    · exact cap_relativeHlawka330Band3Box0910_4_valid
    · exact cap_relativeHlawka330Band3Box0910_5_valid
    · exact cap_relativeHlawka330Band3Box0910_6_valid
    · exact cap_relativeHlawka330Band3Box0910_7_valid
  have hExtra : model_relativeHlawka330Band3Box0910.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0910.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0910,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0910.signs i (model_relativeHlawka330Band3Box0910.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0910 p (559/160 : ℝ) (1119/320:ℚ) (1119/799:ℚ) supportGridRelative1119d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1119d320n64,support_relativeHlawka330Band3Box0910,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0910 valid_relativeHlawka330Band3Box0910
private def cap_relativeHlawka330Band3Box0911_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000289/2000000000000:ℚ),(711/2500000:ℚ),(160147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0911_0_valid : cap_relativeHlawka330Band3Box0911_0.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0911_0) (p:=(559/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0911_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998353654347/10000000000000:ℚ),(58371/20000000:ℚ),(8007/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0911_2_valid : cap_relativeHlawka330Band3Box0911_2.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0911_2) (p:=(559/160:ℚ)) (caps:=![⟨(3881377/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0911_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(39056068971/39062500000:ℚ),(58371/20000000:ℚ),(14219/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0911_3_valid : cap_relativeHlawka330Band3Box0911_3.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0911_3) (p:=(559/160:ℚ)) (caps:=![⟨(3881377/62500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(3881377/62500000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(3881377/62500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0911_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998353731413/5000000000000:ℚ),(145921/50000000:ℚ),(145921/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0911_4_valid : cap_relativeHlawka330Band3Box0911_4.Valid (559/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0911_4) (p:=(559/160:ℚ)) (caps:=![⟨(3881377/62500000000:ℚ),(3881377/62500000000:ℚ)⟩,⟨(3881377/62500000000:ℚ),(6995670697/10000000000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(3881377/62500000000:ℚ)⟩,⟨(6995670697/10000000000000:ℚ),(6995670697/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0911 : ChartReplay 64 114 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1119d320n64 (by decide) (1119/799:ℚ) 113622497957439186147408751782103437166709121934434986544585459637442016885644054082268913450399638263515619786009435245349172679839097312521770333179489874990614076807951970417186005716825374638193901210938825911736282039220052666115424116087198493592773743036849801970794784234809828282768416516267750519826907804713437997102005150752960967468518887014006333792711673890490421117337785074717224581387134448821486634142874421659958616855055493892423964858774432457901662919362871958600817394595052094248080988695116031396022901014293725592690138859583135938161547794486313184631922063582106295316117490806187933571861366565770724845979403275109053543901732013622872715001249043621847501066094108453613530686698017109419390311592944944497705794223376262667046417210094368421790257140427508082842189308521059555696324941182814312208784551499491928445787567857164316369940275332970877895660237270386569317844366260102322437800293792265314122949832260439996798377544862587865388517668837685583823856099945027209831264024122271129575909575784837964626840267894533115719240932280854218631347767907056206482711082677036481609047556768484632278950916220271990554375306488048877485978195460178938869375696161685654625495262107583461418136568487226926689227933126454579024419750382628184451025708263410112918074591604187540562771103525338847420875271971647505889736623230520178614879800352801601111004047513767926524615073124076805118396844078930585074405210973695239110225842591776512875470304371098932677824537064309399930753990312085666198107632105564170598347064200833788119899895852608552540659105956795525761339898531968215050780755215775768234678901876512082834773397741497638778122841393696538920231806700691543956494676136988441060895246487365724708543735799985014636039771671181476068579908937226279398995125260286913360652209153328178199933712991934606020338318517860796709948764685847093921622684460109577359071772168649524697339114884845196070783626859763768685232901793659927893987232833742137961754910047408653427221736802060056286472922525448397327683232048103056389788946237032707814753786826691311503982409887140634610458829011356503112216128060675961710410995345615840998780862847456846410153628747838375717213607653659819952829438093484863432380488963773154212799520780387482009247572891741010097986638779635799352555664668265064664392351268386345525164953476607573073625907603804999440728044670749182476929771309222386563757307605415725572307761000899329748255450729889271645436765368823638272747959815246828525338281993625060536492189925949767365479166177518006946391126881445812094696640048098517225709905719126281392848957351738736777986833317483503940859834244472951594900783412886804749882746859358490384963170655375513995384451727944452626880961722883811822707558844053929674367222875547755160182711660446169717984397791760143144291960080391206396817708387342947805417583366035456922430865846710548654422060499890490166370956241732709 j.val
  caps := ![cap_relativeHlawka330Band3Box0911_0,cap_relativeHlawka330Band3Box0910_0,cap_relativeHlawka330Band3Box0911_2,cap_relativeHlawka330Band3Box0911_3,cap_relativeHlawka330Band3Box0911_4,cap_relativeHlawka330Band3Box0910_1,cap_relativeHlawka330Band3Box0910_3,cap_relativeHlawka330Band3Box0910_5,cap_relativeHlawka330Band3Box0910_2,cap_relativeHlawka330Band3Box0910_4,cap_relativeHlawka330Band3Box0910_6,cap_relativeHlawka330Band3Box0910_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0911_0 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4009810766447126002867415942157017784844480806643913930971156552637402586526932180736703071245340307653914398764490428989608928943519039259586766934130850490265008833442072169363886525056909188482943218034405861327659981915907008864315698124247169 (-69044608601185246059193/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_1 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4010794767420740179251355939728831263621473874277682683139327527884524932342429209884537456759475392132724623145908725809377722753049303305900176879542000149652595760091607902994719185349367665429413895177390462521500891831473547862212734915109122 (-43163469854615940190913/9343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_2 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4010349573269620179307366118746584992332153187304931589240255740161404156737265782344288047073298691569378073158766306251056036458333135396006471682295565815190279937108668211565594275407350545161076753110773611576174268851712976721899886386798850 (-21579339284951703784519/4671875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_3 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4011423800813529724541075216973984096238872012097979164884167676585515082947361702458815776302734081706395341643004082284686130327644931506966872221370750820720970482969074924030068194541248969139418395820552285560482255994094429171617513225851011 (-43170239108417098610289/9343750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_4 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4010663490886592770879490997305700394183959435043977276699838615789257251276435799782497025986468656534712832964879787633805081052302634620387811444013350811739761053834521105399112658018358850830430533021415364267561087944759755056906335088730372 (-345296452489911617652213/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_5 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4011819531841962228099425310989268687702954328811082372381391946978889994214011049012478844969896178269710134149900279053024563948959680858392342900874218629000717951981615962309095284560466098702955364314893078621710704541213652158282729701171460 (-172697992388161823030719/37375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_6 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4009054441700690373246271696855368305088173239601315653694286328366940083703828126625496862711484105935616760810319353921494446758320680143026065964224338782324115568352393234569509114744528410296328144970104032122885949784956405508979070419828865 (-172578960813050420590193/37375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_7 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4011314768358779493077232848312894622757731922715937321553089760269780967795123964779428907998397179807120579836760960187705259956206535750536105044444335686984114990729002256989515040610860328548119771240273615407758339544701894919484427629945089 (-34535252283908214830807/7475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_8 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4008572313000875462120659468085297814498479717793842903714973619578620656339868630036522079030610018920796036280818504171501669399432672776759515162417885151543892622208036471991187238600245969944364027307207981202371374489737262083190027613561089 (-86279104881900038480579/18687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_9 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4011504416066145826048005964557513106161850112207690259742068427980400567709080827703491039176825711319160718047583436132128875507980570550716228026046534426235960268993478807027069287065630939127759459155254531205762909452604100315172477647032448 (-34536885008428708926693/7475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_10 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4010953914171462969292154720203180319639833522270773577999435695714200994903931411229916399853337053804895775505852632651896879856051479337539093871630303842028287910903623894306412248883760224493225930965770604406459416766219385192214352073326720 (-21582590912412576430023/4671875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_11 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4010485199641307729233948165980845539986688952687606142266236733032543842339047102864307297811353950537947311436000854584594375136749868015787600237447041731161496409677090690208537895524055979344980389648788004655553694455295255239826788409073925 (-69056221226410558420807/14950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_12 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4011181616445572665633064143632083472215314350193977186101217490140915605751969467213621176698261799992961585476343838787514727365690516941306407966260884293785009708017851429139586570143977121977238645827927545840626569278631841685640004211761409 (-345341060913829553468281/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_13 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4011203313539411007099338080304788856766211694260148076299513217112108986051326615999330743633338973817552271493016444197383846060658535576249104435033629760517123441450700517518353078934437616747114606092430786442591667058319691724510298772267269 (-345342930281855823840597/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_14 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4010950059225618803487738327999431735184363011592510863571152081865865579657319431339397418598444631010350234876145636593117175058048121086042003274857453031578190413222511002747880124870287618155744551629453120917236095974678375577651909665042562 (-345321127394802290068281/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_15 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4007804970402466513297938810350869177017600788456584390163354760853094213679632208304649776248857683976308149322682608202951518259309328367987010791792429357553751984247144172985433026226706575770147877567999969562532046604308744797810513241882754 (-345050347939354512168281/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_16 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4011332219802803002775188990909294766754163733941687828428780525006283705480547691415432230569241953881932064408243447855774992258861231625177148837286481653821626089503051110185860552240469315985338716326973355210690930809836584064497965455753346 (-345354027195384657618281/74750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_17 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4010794168341318818241520719484660220643162454580959903883528731521628177258067462115944838479599670385855825639804906494094351459492214021820457553370785487959067856189445298788955826676877770873009833092921419454928755664395958431906720049545346 (-10790865711786620155301/2335937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0911_18 : ReplayLeaf 114 12 := (decodeReplayLeaf 16 4010901533792460232524613180099591789981147763666424458215372018555025768729242088484913862296532730021182287800149318738903736507916395211419102519075038436001646114726361943406847042761295176070471513170618991578259556870494393400933057272930571 (-172658474414476115348463/37375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0911 : ChartTree 114 12 :=
  .split 2 true
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band3Box0911_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0911_1)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka330Band3Box0911_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band3Box0911_3)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band3Box0911_4)
                        (.leaf leaf_relativeHlawka330Band3Box0911_5))))))
              (.leaf leaf_relativeHlawka330Band3Box0911_6))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0911_7)
              (.leaf leaf_relativeHlawka330Band3Box0911_8)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0911_9)
              (.leaf leaf_relativeHlawka330Band3Box0911_10))
            (.leaf leaf_relativeHlawka330Band3Box0911_11)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0911_12)
          (.leaf leaf_relativeHlawka330Band3Box0911_13)))
      (.split 1 false
        (.split 2 false
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0911_14)
            (.leaf leaf_relativeHlawka330Band3Box0911_15))
          (.leaf leaf_relativeHlawka330Band3Box0911_16))
        (.leaf leaf_relativeHlawka330Band3Box0911_17)))
    (.leaf leaf_relativeHlawka330Band3Box0911_18)

private def supportIndex_relativeHlawka330Band3Box0911 {n : ℕ} (start : ℕ) (h : start+n≤114)
    (j : Fin n) : Fin 114 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0911_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0911.support (supportIndex_relativeHlawka330Band3Box0911 0 (by decide) j)).witness).Valid supportGridRelative1119d320n64 (1119/799:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0911_through114 : ∀ j : Fin 50, ((model_relativeHlawka330Band3Box0911.support (supportIndex_relativeHlawka330Band3Box0911 64 (by decide) j)).witness).Valid supportGridRelative1119d320n64 (1119/799:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0911 : ∀ j, ((model_relativeHlawka330Band3Box0911.support j).witness).Valid supportGridRelative1119d320n64 (1119/799:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0911 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0911_through64 a
    rwa [hEq] at hValid
  by_cases ht114 : j.val<114
  · let a : Fin 50 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0911 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0911_through114 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0911_0_valid : leaf_relativeHlawka330Band3Box0911_0.Valid model_relativeHlawka330Band3Box0911 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0911_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_1_valid : leaf_relativeHlawka330Band3Box0911_1.Valid model_relativeHlawka330Band3Box0911 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0911_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_2_valid : leaf_relativeHlawka330Band3Box0911_2.Valid model_relativeHlawka330Band3Box0911 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0911_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_3_valid : leaf_relativeHlawka330Band3Box0911_3.Valid model_relativeHlawka330Band3Box0911 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0911_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_4_valid : leaf_relativeHlawka330Band3Box0911_4.Valid model_relativeHlawka330Band3Box0911 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0911_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_5_valid : leaf_relativeHlawka330Band3Box0911_5.Valid model_relativeHlawka330Band3Box0911 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band3Box0911_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_6_valid : leaf_relativeHlawka330Band3Box0911_6.Valid model_relativeHlawka330Band3Box0911 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0911_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_7_valid : leaf_relativeHlawka330Band3Box0911_7.Valid model_relativeHlawka330Band3Box0911 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0911_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_8_valid : leaf_relativeHlawka330Band3Box0911_8.Valid model_relativeHlawka330Band3Box0911 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0911_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_9_valid : leaf_relativeHlawka330Band3Box0911_9.Valid model_relativeHlawka330Band3Box0911 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0911_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_10_valid : leaf_relativeHlawka330Band3Box0911_10.Valid model_relativeHlawka330Band3Box0911 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0911_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_11_valid : leaf_relativeHlawka330Band3Box0911_11.Valid model_relativeHlawka330Band3Box0911 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0911_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_12_valid : leaf_relativeHlawka330Band3Box0911_12.Valid model_relativeHlawka330Band3Box0911 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band3Box0911_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_13_valid : leaf_relativeHlawka330Band3Box0911_13.Valid model_relativeHlawka330Band3Box0911 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0911_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_14_valid : leaf_relativeHlawka330Band3Box0911_14.Valid model_relativeHlawka330Band3Box0911 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0911_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_15_valid : leaf_relativeHlawka330Band3Box0911_15.Valid model_relativeHlawka330Band3Box0911 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0911_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_16_valid : leaf_relativeHlawka330Band3Box0911_16.Valid model_relativeHlawka330Band3Box0911 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0911_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_17_valid : leaf_relativeHlawka330Band3Box0911_17.Valid model_relativeHlawka330Band3Box0911 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0911_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0911_18_valid : leaf_relativeHlawka330Band3Box0911_18.Valid model_relativeHlawka330Band3Box0911 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0911) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band3Box0911_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0911 : tree_relativeHlawka330Band3Box0911.Valid model_relativeHlawka330Band3Box0911 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0911_0_valid,⟨leaf_relativeHlawka330Band3Box0911_1_valid,⟨leaf_relativeHlawka330Band3Box0911_2_valid,⟨leaf_relativeHlawka330Band3Box0911_3_valid,⟨leaf_relativeHlawka330Band3Box0911_4_valid,leaf_relativeHlawka330Band3Box0911_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0911_6_valid⟩,⟨leaf_relativeHlawka330Band3Box0911_7_valid,leaf_relativeHlawka330Band3Box0911_8_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0911_9_valid,leaf_relativeHlawka330Band3Box0911_10_valid⟩,leaf_relativeHlawka330Band3Box0911_11_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0911_12_valid,leaf_relativeHlawka330Band3Box0911_13_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0911_14_valid,leaf_relativeHlawka330Band3Box0911_15_valid⟩,leaf_relativeHlawka330Band3Box0911_16_valid⟩,leaf_relativeHlawka330Band3Box0911_17_valid⟩⟩,leaf_relativeHlawka330Band3Box0911_18_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0911 (p : ℝ) (hpa : (559/160 : ℝ)≤p) (hpb : p≤(1119/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (113929547/89700000 : ℝ) (6741657249/3214250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0911.orders model_relativeHlawka330Band3Box0911.signs := by
    simpa only [model_relativeHlawka330Band3Box0911,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0911.orders model_relativeHlawka330Band3Box0911.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0911.orders model_relativeHlawka330Band3Box0911.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0911.caps j).Valid (559/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0911_0_valid
    · exact cap_relativeHlawka330Band3Box0910_0_valid
    · exact cap_relativeHlawka330Band3Box0911_2_valid
    · exact cap_relativeHlawka330Band3Box0911_3_valid
    · exact cap_relativeHlawka330Band3Box0911_4_valid
    · exact cap_relativeHlawka330Band3Box0910_1_valid
    · exact cap_relativeHlawka330Band3Box0910_3_valid
    · exact cap_relativeHlawka330Band3Box0910_5_valid
    · exact cap_relativeHlawka330Band3Box0910_2_valid
    · exact cap_relativeHlawka330Band3Box0910_4_valid
    · exact cap_relativeHlawka330Band3Box0910_6_valid
    · exact cap_relativeHlawka330Band3Box0910_7_valid
  have hExtra : model_relativeHlawka330Band3Box0911.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0911.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0911,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0911.signs i (model_relativeHlawka330Band3Box0911.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0911 p (559/160 : ℝ) (1119/320:ℚ) (1119/799:ℚ) supportGridRelative1119d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1119d320n64,support_relativeHlawka330Band3Box0911,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0911 valid_relativeHlawka330Band3Box0911
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (559/160 : ℝ)≤p) (hb : p≤(1119/320 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (113929547/89700000 : ℝ) (6741657249/3214250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0910 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0911 p ha hb X h he ht

#print axioms solution
