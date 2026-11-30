-- Prove2me | solution 1 for Hlawka320.b0r83s0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:08:42.151234+00:00
-- url     : https://prove2.me/submissions/01604906-cb9c-4361-9650-ff6d399a20ec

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

def gridExponentsRelative103d32n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113535518719, 10113535518722), (10227468408231, 10227468408234), (10341796986553, 10341796986556),
  (10456519591635, 10456519591638), (10571634580967, 10571634580970), (10687140331204, 10687140331207), (10803035237805, 10803035237808),
  (10919317714672, 10919317714675), (11035986193807, 11035986193810), (11153039124975, 11153039124978), (11270474975371, 11270474975374),
  (11388292229306, 11388292229309), (11506489387891, 11506489387894), (11625064968731, 11625064968734), (11744017505635, 11744017505638),
  (11863345548319, 11863345548322), (11983047662130, 11983047662133), (12103122427765, 12103122427768), (12223568441010, 12223568441013),
  (12344384312470, 12344384312473), (12465568667319, 12465568667322), (12587120145048, 12587120145051), (12709037399221, 12709037399224),
  (12831319097239, 12831319097242), (12953963920106, 12953963920109), (13076970562200, 13076970562203), (13200337731057, 13200337731060),
  (13324064147149, 13324064147152), (13448148543674, 13448148543677), (13572589666350, 13572589666353), (13697386273211, 13697386273214),
  (13822537134412, 13822537134415), (13948041032031, 13948041032034), (14073896759885, 14073896759888), (14200103123341, 14200103123344),
  (14326658939139, 14326658939142), (14453563035210, 14453563035213), (14580814250507, 14580814250510), (14708411434835, 14708411434838),
  (14836353448683, 14836353448686), (14964639163063, 14964639163066), (15093267459351, 15093267459354), (15222237229132, 15222237229135),
  (15351547374046, 15351547374049), (15481196805639, 15481196805642), (15611184445221, 15611184445224), (15741509223714, 15741509223717),
  (15872170081521, 15872170081524), (16003165968384, 16003165968387), (16134495843248, 16134495843251), (16266158674134, 16266158674137),
  (16398153438002, 16398153438005), (16530479120634, 16530479120637), (16663134716499, 16663134716502), (16796119228641, 16796119228644),
  (16929431668552, 16929431668555), (17063071056059, 17063071056062), (17197036419207, 17197036419210), (17331326794147, 17331326794150),
  (17465941225025, 17465941225028), (17600878763875, 17600878763878), (17736138470510, 17736138470513), (17871719412419, 17871719412422),
  (18007620664663, 18007620664666), (18143841309778, 18143841309781), (18280380437671, 18280380437674), (18417237145527, 18417237145530),
  (18554410537712, 18554410537715), (18691899725680, 18691899725683), (18829703827881, 18829703827884), (18967821969670, 18967821969673),
  (19106253283221, 19106253283224), (19244996907437, 19244996907440), (19384051987866, 19384051987869), (19523417676617, 19523417676620),
  (19663093132278, 19663093132281), (19803077519832, 19803077519835), (19943370010583, 19943370010586), (20083969782072, 20083969782075),
  (20224876018003, 20224876018006), (20366087908168, 20366087908171), (20507604648371, 20507604648374), (20649425440353, 20649425440356),
  (20791549491728, 20791549491731), (20933976015901, 20933976015904), (21076704232009, 21076704232012), (21219733364846, 21219733364849),
  (21363062644798, 21363062644801), (21506691307780, 21506691307783), (21650618595163, 21650618595166), (21794843753720, 21794843753723),
  (21939366035555, 21939366035558), (22084184698046, 22084184698049), (22229299003781, 22229299003784), (22374708220500, 22374708220503),
  (22520411621037, 22520411621040), (22666408483260, 22666408483263), (22812698090012, 22812698090015), (22959279729060, 22959279729063),
  (23106152693037, 23106152693040), (23253316279385, 23253316279388), (23400769790307, 23400769790310), (23548512532710, 23548512532713),
  (23696543818151, 23696543818154), (23844862962795, 23844862962798), (23993469287352, 23993469287355), (24142362117039, 24142362117042),
  (24291540781524, 24291540781527), (24441004614878, 24441004614881), (24590752955533, 24590752955536), (24740785146230, 24740785146233),
  (24891100533974, 24891100533977), (25041698469989, 25041698469992), (25192578309677, 25192578309680), (25343739412567, 25343739412570),
  (25495181142276, 25495181142279), (25646902866467, 25646902866470), (25798903956805, 25798903956808), (25951183788914, 25951183788917),
  (26103741742340, 26103741742343), (26256577200508, 26256577200511), (26409689550683, 26409689550686), (26563078183931, 26563078183934),
  (26716742495079, 26716742495082), (26870681882678, 26870681882681), (27024895748967, 27024895748970), (27179383499834, 27179383499837),
  (27334144544777, 27334144544780)
]

def supportGridRelative103d32n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative103d32n128[i.val]!⟩

theorem supportGridValidRelative103d32n128 : supportGridRelative103d32n128.Valid (103/71:ℚ) (103/71:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2059/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2404215541607/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (333220007951/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12404215541607/10000000000000 : ℝ) ^ (2059/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12404215541607/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2059/640:ℚ)) ⟨12404215541607, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (7035157790681/5000000000000 : ℝ) ^ (2059/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7035157790681/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(2059/640:ℚ)) ⟨7035157790681, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2059/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(120351659/102950000:ℚ),(295489101/128687500:ℚ),(709413/1000000:ℚ),(2404215541607/10000000000000:ℚ),(333220007951/2000000000000:ℚ)⟩
private def cap_relativeHlawka320b0r83Branch00_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(5000000001397/5000000000000:ℚ),(154521/50000000:ℚ),(8311/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch00_0_valid : cap_relativeHlawka320b0r83Branch00_0.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch00_0) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r83Branch00_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001397/5000000000000:ℚ),(8311/12500000:ℚ),(154521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch00_1_valid : cap_relativeHlawka320b0r83Branch00_1.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch00_1) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(2611261/19531250000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2611261/19531250000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r83Branch00_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998484038897/5000000000000:ℚ),(137899/25000000:ℚ),(154507/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch00_2_valid : cap_relativeHlawka320b0r83Branch00_2.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch00_2) (p:=(2059/640:ℚ)) (caps:=![⟨(2611261/19531250000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2611261/19531250000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r83Branch00_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998484038897/5000000000000:ℚ),(154507/50000000:ℚ),(137899/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch00_3_valid : cap_relativeHlawka320b0r83Branch00_3.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch00_3) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r83Branch00_4 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4998484038897/5000000000000:ℚ),(33241/50000000:ℚ),(137899/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch00_4_valid : cap_relativeHlawka320b0r83Branch00_4.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch00_4) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(2611261/19531250000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(2611261/19531250000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r83Branch00_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(312310523057/312500000000:ℚ),(275773/50000000:ℚ),(275773/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch00_5_valid : cap_relativeHlawka320b0r83Branch00_5.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch00_5) (p:=(2059/640:ℚ)) (caps:=![⟨(2611261/19531250000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(2611261/19531250000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r83Branch00 : ChartReplay 128 35 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n128 (by decide) (103/71:ℚ) 694204712335313555393441334686941078168916295437755370339600209356359801863796097838397127646320433120713228371234127234589669316721361469864818599263749630205251966223008993491325495667195387976308612438621668011885893940027732971404411012264577788798880103130416862642456469698991378611116933763420332504079065675539194855935819524252057657353244480555458244342083615797572681420756008418970780104527981901414598367667216594513193253358076085360870234906718134977167421304638529661254087081700634299836748628799707636806278394400868649644236500363950034790671687625317176890040083201838305455037874057848212584865455642004885711599357819484795578407410993147111794289058853947799274300985517897994889616999167500284776426706576046883549637627450813944065820350571249702067907142943344450064611858243867951986478505146399571137231310372857174202646319817390676422206338498328491725761957504604931210306514 j.val
  caps := ![cap_relativeHlawka320b0r83Branch00_0,cap_relativeHlawka320b0r83Branch00_1,cap_relativeHlawka320b0r83Branch00_2,cap_relativeHlawka320b0r83Branch00_3,cap_relativeHlawka320b0r83Branch00_4,cap_relativeHlawka320b0r83Branch00_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r83Branch00_0 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3484910687131972003297618896807088484716285623411857956756194251697712390050823558430702208018057723961804929215212309852147131991812388176651872931002539702316900228343188173115517869383954400643590290597870974585709870002061885089375405118156931 (-20661065157269391189/5147500000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch00_1 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3485141072240014209752494098066465831331940112825578218327241687747262052317631913262852263610050106855428690260671529211138416908415659813851437480699753066984558651045370609202929291372113536400824306072509713210565417518377005890540430622716035 (-51656077650936523075869/12868750000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch00_2 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3485172771355502099694250913149376653118179323490053923336707083582951768502427120238823729573711894229952831767546923364737350906394867727463917786092018386962073552006454589135940515351449631295786489940780549839242390813509331313096665598443779 (-51656548142279052678369/12868750000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch00_3 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3484736016410147949758055594009118544928828478759518395877312264094713140277327460665498527752364183302400777682776464541379526389643876144752419530458214097006642186134413353037752389378813194621578251429815877244096985311522043061465619902410881 (-41320059571862427939/10295000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch00_4 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3485224552655082045932677539755240125047879481545112479489214921086585237931269390145320944172037941703041864864748639160402396659277655663302092708692168335295093680421400422727591261403416312774325703707842022565468911457212441559319876121051397 (-3228582146513970979641/804296875000000000000:ℚ) true)

private def tree_relativeHlawka320b0r83Branch00 : ChartTree 35 6 :=
  .split 0 true
    (.split 1 false
      (.leaf leaf_relativeHlawka320b0r83Branch00_0)
      (.leaf leaf_relativeHlawka320b0r83Branch00_1))
    (.split 1 false
      (.leaf leaf_relativeHlawka320b0r83Branch00_2)
      (.split 0 false
        (.leaf leaf_relativeHlawka320b0r83Branch00_3)
        (.leaf leaf_relativeHlawka320b0r83Branch00_4)))

private theorem support_relativeHlawka320b0r83Branch00 : ∀ j, ((model_relativeHlawka320b0r83Branch00.support j).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r83Branch00_0_valid : leaf_relativeHlawka320b0r83Branch00_0.Valid model_relativeHlawka320b0r83Branch00 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch00) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320b0r83Branch00_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch00_1_valid : leaf_relativeHlawka320b0r83Branch00_1.Valid model_relativeHlawka320b0r83Branch00 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch00) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320b0r83Branch00_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch00_2_valid : leaf_relativeHlawka320b0r83Branch00_2.Valid model_relativeHlawka320b0r83Branch00 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch00) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320b0r83Branch00_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch00_3_valid : leaf_relativeHlawka320b0r83Branch00_3.Valid model_relativeHlawka320b0r83Branch00 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch00) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320b0r83Branch00_3 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch00_4_valid : leaf_relativeHlawka320b0r83Branch00_4.Valid model_relativeHlawka320b0r83Branch00 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch00) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320b0r83Branch00_4 (by decide +kernel)

private theorem valid_relativeHlawka320b0r83Branch00 : tree_relativeHlawka320b0r83Branch00.Valid model_relativeHlawka320b0r83Branch00 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false) := by
  exact ⟨⟨leaf_relativeHlawka320b0r83Branch00_0_valid,leaf_relativeHlawka320b0r83Branch00_1_valid⟩,⟨leaf_relativeHlawka320b0r83Branch00_2_valid,⟨leaf_relativeHlawka320b0r83Branch00_3_valid,leaf_relativeHlawka320b0r83Branch00_4_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r83Branch00 (p : ℝ) (hpa : (2059/640 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r83Branch00.orders model_relativeHlawka320b0r83Branch00.signs := by
    simpa only [model_relativeHlawka320b0r83Branch00,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r83Branch00.orders model_relativeHlawka320b0r83Branch00.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r83Branch00.orders model_relativeHlawka320b0r83Branch00.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r83Branch00.caps j).Valid (2059/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r83Branch00_0_valid
    · exact cap_relativeHlawka320b0r83Branch00_1_valid
    · exact cap_relativeHlawka320b0r83Branch00_2_valid
    · exact cap_relativeHlawka320b0r83Branch00_3_valid
    · exact cap_relativeHlawka320b0r83Branch00_4_valid
    · exact cap_relativeHlawka320b0r83Branch00_5_valid
  have hExtra : model_relativeHlawka320b0r83Branch00.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r83Branch00.extra.bound := by
    simp only [model_relativeHlawka320b0r83Branch00,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r83Branch00.signs i (model_relativeHlawka320b0r83Branch00.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r83Branch00 p (2059/640 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n128,support_relativeHlawka320b0r83Branch00,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r83Branch00] using hRegion) tree_relativeHlawka320b0r83Branch00 valid_relativeHlawka320b0r83Branch00
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0r83Branch10_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998484038897/5000000000000:ℚ),(137899/25000000:ℚ),(33241/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch10_2_valid : cap_relativeHlawka320b0r83Branch10_2.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch10_2) (p:=(2059/640:ℚ)) (caps:=![⟨(2611261/19531250000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2611261/19531250000:ℚ),(2611261/19531250000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(2611261/19531250000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r83Branch10 : ChartReplay 128 21 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n128 (by decide) (103/71:ℚ) 1080666689981343938580469051616879172269670093917183922575690004158713651599897521026488192742910668228921954208241534262991607105791660924642310325806018598721447776265731090979929217923468592428551237107733768020138561807193209787211925725179831293114767518465461740771369839407810297827950905161729654486589750545348039666934171071895015476467415746405792653803281865505222020366041332591782229779285155536988407145720296951222386454732498548213451681929156915880397164932135169309994994355043506533100308319419392838007656762448300644526814 j.val
  caps := ![cap_relativeHlawka320b0r83Branch00_1,cap_relativeHlawka320b0r83Branch00_2,cap_relativeHlawka320b0r83Branch10_2,cap_relativeHlawka320b0r83Branch00_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r83Branch10_0 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3485172015994492151069151398249018349591716074433533527271883270891055699445436774945348708066505309693842111653847308470107284647383995183382500381072866955878694962770460529232562871650208514551278896868543917271325958411338359142353338197618817 (-103313073636004015732881/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch10_1 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3485060326752741405070220222482616762234275185054987019130603101238912632487806118701262586176775737191967060226679727317673475784765822329602267258115431033319049561555476407028814302961016048974155614949703912887644805514009232211534126398079107 (-41323905190293294357/10295000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch10_2 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3485223276355444538789827930261084657054922006503106680779245080543442626443109715731993385164392394296606096515273599168544081785857418349503145198388791910346584554496996326488678620672636804006901619062101428366561578993962758531400342167798019 (-82651673580207967809/20590000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r83Branch10 : ChartTree 21 4 :=
  .split 0 false
    (.leaf leaf_relativeHlawka320b0r83Branch10_0)
    (.split 0 true
      (.leaf leaf_relativeHlawka320b0r83Branch10_1)
      (.leaf leaf_relativeHlawka320b0r83Branch10_2))

private theorem support_relativeHlawka320b0r83Branch10 : ∀ j, ((model_relativeHlawka320b0r83Branch10.support j).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r83Branch10_0_valid : leaf_relativeHlawka320b0r83Branch10_0.Valid model_relativeHlawka320b0r83Branch10 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch10) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320b0r83Branch10_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch10_1_valid : leaf_relativeHlawka320b0r83Branch10_1.Valid model_relativeHlawka320b0r83Branch10 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch10) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka320b0r83Branch10_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch10_2_valid : leaf_relativeHlawka320b0r83Branch10_2.Valid model_relativeHlawka320b0r83Branch10 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch10) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 0 true true) leaf_relativeHlawka320b0r83Branch10_2 (by decide +kernel)

private theorem valid_relativeHlawka320b0r83Branch10 : tree_relativeHlawka320b0r83Branch10.Valid model_relativeHlawka320b0r83Branch10 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) := by
  exact ⟨leaf_relativeHlawka320b0r83Branch10_0_valid,⟨leaf_relativeHlawka320b0r83Branch10_1_valid,leaf_relativeHlawka320b0r83Branch10_2_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r83Branch10 (p : ℝ) (hpa : (2059/640 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r83Branch10.orders model_relativeHlawka320b0r83Branch10.signs := by
    simpa only [model_relativeHlawka320b0r83Branch10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r83Branch10.orders model_relativeHlawka320b0r83Branch10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r83Branch10.orders model_relativeHlawka320b0r83Branch10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r83Branch10.caps j).Valid (2059/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r83Branch00_1_valid
    · exact cap_relativeHlawka320b0r83Branch00_2_valid
    · exact cap_relativeHlawka320b0r83Branch10_2_valid
    · exact cap_relativeHlawka320b0r83Branch00_5_valid
  have hExtra : model_relativeHlawka320b0r83Branch10.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r83Branch10.extra.bound := by
    simp only [model_relativeHlawka320b0r83Branch10,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r83Branch10.signs i (model_relativeHlawka320b0r83Branch10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r83Branch10 p (2059/640 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n128,support_relativeHlawka320b0r83Branch10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r83Branch10] using hRegion) tree_relativeHlawka320b0r83Branch10 valid_relativeHlawka320b0r83Branch10
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def model_relativeHlawka320b0r83Branch20 : ChartReplay 128 31 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n128 (by decide) (103/71:ℚ) 19333571313466955047874266852447128601518628014611700444834395231221920804806530246704094968233444620122779462372171973184755303822836215501766386013601871103566248496479959361856530034768841962858900880476067146575396828538667470433379592407832343379998819659327499832769536301971073797426447016707079866846067859733962081666136519972207251462911313019465897679218865556591396949471335354728788845850797711988579017548762885255997445960578713694421733376932574797403848113242694957126762761082909597551709594704208389805878064420850780990838586973146326585223077698103922570573785876188112613340286592948179185437437066863497011708244080771835330079754562511573853420057873408087251898696093788922923985156599014194978101749871702472972607920887502515223704485892854002743207151916926945293584354944848 j.val
  caps := ![cap_relativeHlawka320b0r83Branch00_1,cap_relativeHlawka320b0r83Branch10_2,cap_relativeHlawka320b0r83Branch00_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r83Branch20_0 : ReplayLeaf 31 3 := (decodeReplayLeaf 16 3485154642691262559466588242347019605507727196856107400326558173460639847223218153940177314642469419725465953150406586367694714461510433572633305992149066093416334535874407397437256592196739331404925671890412968860381191711767373850535219946897537 (-51656277884797882807119/12868750000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch20_1 : ReplayLeaf 31 3 := (decodeReplayLeaf 16 3485158862294146118574193035723322969026305826590213758110153961350547679549022702399394108833058667556076612327093165460839366076621901138921823493846703857449864978198526800330500630066721037240866577228465004577106128078620636851655686474416257 (-103312681968893613486393/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch20_2 : ReplayLeaf 31 3 := (decodeReplayLeaf 16 3485162691193058354130150764829264741821302688158016438278056144766358834787383154122983897851129894777322619661306880302898948237728751982005962362887876563673711794481204856068508086042245089045690126222714245503385309361748017613538565306536065 (-103312797696538438228893/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch20_3 : ReplayLeaf 31 3 := (decodeReplayLeaf 16 3485151230543251788889427603276319561411847365585036289554070146924542788331586896779928963274178744869498072513207170954831438948175478079247869037956419470220544095112207774002882035855513889004008328027572966765832999608050564424634638537818241 (-103312456016965638816393/25737500000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r83Branch20 : ChartTree 31 3 :=
  .split 2 true
    (.split 1 true
      (.leaf leaf_relativeHlawka320b0r83Branch20_0)
      (.leaf leaf_relativeHlawka320b0r83Branch20_1))
    (.split 1 true
      (.leaf leaf_relativeHlawka320b0r83Branch20_2)
      (.leaf leaf_relativeHlawka320b0r83Branch20_3))

private theorem support_relativeHlawka320b0r83Branch20 : ∀ j, ((model_relativeHlawka320b0r83Branch20.support j).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r83Branch20_0_valid : leaf_relativeHlawka320b0r83Branch20_0.Valid model_relativeHlawka320b0r83Branch20 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch20) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320b0r83Branch20_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch20_1_valid : leaf_relativeHlawka320b0r83Branch20_1.Valid model_relativeHlawka320b0r83Branch20 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch20) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320b0r83Branch20_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch20_2_valid : leaf_relativeHlawka320b0r83Branch20_2.Valid model_relativeHlawka320b0r83Branch20 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch20) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320b0r83Branch20_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch20_3_valid : leaf_relativeHlawka320b0r83Branch20_3.Valid model_relativeHlawka320b0r83Branch20 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch20) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320b0r83Branch20_3 (by decide +kernel)

private theorem valid_relativeHlawka320b0r83Branch20 : tree_relativeHlawka320b0r83Branch20.Valid model_relativeHlawka320b0r83Branch20 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) := by
  exact ⟨⟨leaf_relativeHlawka320b0r83Branch20_0_valid,leaf_relativeHlawka320b0r83Branch20_1_valid⟩,⟨leaf_relativeHlawka320b0r83Branch20_2_valid,leaf_relativeHlawka320b0r83Branch20_3_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r83Branch20 (p : ℝ) (hpa : (2059/640 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r83Branch20.orders model_relativeHlawka320b0r83Branch20.signs := by
    simpa only [model_relativeHlawka320b0r83Branch20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r83Branch20.orders model_relativeHlawka320b0r83Branch20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r83Branch20.orders model_relativeHlawka320b0r83Branch20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r83Branch20.caps j).Valid (2059/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r83Branch00_1_valid
    · exact cap_relativeHlawka320b0r83Branch10_2_valid
    · exact cap_relativeHlawka320b0r83Branch00_5_valid
  have hExtra : model_relativeHlawka320b0r83Branch20.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r83Branch20.extra.bound := by
    simp only [model_relativeHlawka320b0r83Branch20,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r83Branch20.signs i (model_relativeHlawka320b0r83Branch20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r83Branch20 p (2059/640 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n128,support_relativeHlawka320b0r83Branch20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r83Branch20] using hRegion) tree_relativeHlawka320b0r83Branch20 valid_relativeHlawka320b0r83Branch20
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0r83Branch40_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2492981967717/2500000000000:ℚ),(154389/50000000:ℚ),(2554813/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch40_0_valid : cap_relativeHlawka320b0r83Branch40_0.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch40_0) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r83Branch40_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001397/5000000000000:ℚ),(154521/50000000:ℚ),(154521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch40_1_valid : cap_relativeHlawka320b0r83Branch40_1.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch40_1) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r83Branch40 : ChartReplay 128 8 2 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n128 (by decide) (103/71:ℚ) 323276336458948543113039104248508028881165928827389305298310184018293949602908059647510722798392906332427603884629300361375449462084791908281750142825118566832329603611775744187873215309819116636625982680144 j.val
  caps := ![cap_relativeHlawka320b0r83Branch40_0,cap_relativeHlawka320b0r83Branch40_1]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r83Branch40_0 : ReplayLeaf 8 2 := (decodeReplayLeaf 16 3482577012315121094516095101649532515293396567709825414831351795722670033206871642535837075286836601510037506857155509758605219322048744533048151356181156721057855700751948737522729536999868855983689165587450721594717393052594595861065198612402306 (-103236146633295238669131/25737500000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r83Branch40 : ChartTree 8 2 :=
  .leaf leaf_relativeHlawka320b0r83Branch40_0

private theorem support_relativeHlawka320b0r83Branch40 : ∀ j, ((model_relativeHlawka320b0r83Branch40.support j).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r83Branch40_0_valid : leaf_relativeHlawka320b0r83Branch40_0.Valid model_relativeHlawka320b0r83Branch40 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch40) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320b0r83Branch40_0 (by decide +kernel)

private theorem valid_relativeHlawka320b0r83Branch40 : tree_relativeHlawka320b0r83Branch40.Valid model_relativeHlawka320b0r83Branch40 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) := by
  exact leaf_relativeHlawka320b0r83Branch40_0_valid

theorem middlePrimal_replay_relativeHlawka320b0r83Branch40 (p : ℝ) (hpa : (2059/640 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r83Branch40.orders model_relativeHlawka320b0r83Branch40.signs := by
    simpa only [model_relativeHlawka320b0r83Branch40,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r83Branch40.orders model_relativeHlawka320b0r83Branch40.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r83Branch40.orders model_relativeHlawka320b0r83Branch40.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r83Branch40.caps j).Valid (2059/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r83Branch40_0_valid
    · exact cap_relativeHlawka320b0r83Branch40_1_valid
  have hExtra : model_relativeHlawka320b0r83Branch40.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r83Branch40.extra.bound := by
    simp only [model_relativeHlawka320b0r83Branch40,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r83Branch40.signs i (model_relativeHlawka320b0r83Branch40.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r83Branch40 p (2059/640 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n128,support_relativeHlawka320b0r83Branch40,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r83Branch40] using hRegion) tree_relativeHlawka320b0r83Branch40 valid_relativeHlawka320b0r83Branch40
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0r83Branch50_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2492981967717/2500000000000:ℚ),(2554813/100000000:ℚ),(154389/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch50_1_valid : cap_relativeHlawka320b0r83Branch50_1.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch50_1) (p:=(2059/640:ℚ)) (caps:=![⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r83Branch50 : ChartReplay 128 33 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n128 (by decide) (103/71:ℚ) 117539008063492460252189362408343373226612642577551253914777032336474527262085323913936874654818806203087980417162426667831538470166963325512354191212227292904076511306148044367334479770088329119839528260249496688298221546694278488534997218933663797228558373507711043828937622545073076577832486469166900616017811900605230275412739751772348008466449035530319982758719481902586446182028230560353429958882584400865753026524801706534915844117673054782223352832334906905869084418448729015015170846041905018135218986044221310814749315769848008795446583368563491779584976248787435693456465576274810322945812200227047309185830932195134875180645721749792572361526033143355664232441925528876814910397594689669113071579989076071007324997734840354203660623673503610449876989866770510297326412590137764129120922519451473660891332501517101605977695511767816374362441361 j.val
  caps := ![cap_relativeHlawka320b0r83Branch40_1,cap_relativeHlawka320b0r83Branch50_1,cap_relativeHlawka320b0r83Branch00_1,cap_relativeHlawka320b0r83Branch00_2,cap_relativeHlawka320b0r83Branch40_0]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r83Branch50_0 : ReplayLeaf 33 5 := (decodeReplayLeaf 16 3483836094931023086173300782060680792537184011265357941550849400525044601269993389836405446379628440581496072097682151595650689978260531600025782301065085917215872835719404435519973211956629813259988238066922398504274401258379482649111058566267136 (-103273469994490715926887/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch50_1 : ReplayLeaf 33 5 := (decodeReplayLeaf 16 3484850727095939039503420487390759843972347022752111294172411931568134737631433966413247088721135700506174203099278114870998372532329658014702902686135453850061095194796147609541501494943107764260108595890517018443436983845064736194023028561817729 (-3305713539344316543/823600000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch50_2 : ReplayLeaf 33 5 := (decodeReplayLeaf 16 3485156179460214061415250482605140293788801153417454130976101790727662473793999492860619894427268964700172589643759258467949254876536952512898762418940764489338714155422929660357773973647727227544734858485785035706632818179978387885597887031591171 (-12914075599368892981311/3217187500000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch50_3 : ReplayLeaf 33 5 := (decodeReplayLeaf 16 3481148312082082046306727071115148647942607333206924676194572022095778013256484813601035815269379464783219430822558478786939301136858892665380629468018527374928240023964834351199321367897895973791630800053383817866446175057959309058688526196883586 (-103193795893592313435381/25737500000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r83Branch50 : ChartTree 33 5 :=
  .split 0 true
    (.split 2 false
      (.leaf leaf_relativeHlawka320b0r83Branch50_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka320b0r83Branch50_1)
        (.leaf leaf_relativeHlawka320b0r83Branch50_2)))
    (.leaf leaf_relativeHlawka320b0r83Branch50_3)

private theorem support_relativeHlawka320b0r83Branch50 : ∀ j, ((model_relativeHlawka320b0r83Branch50.support j).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r83Branch50_0_valid : leaf_relativeHlawka320b0r83Branch50_0.Valid model_relativeHlawka320b0r83Branch50 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch50) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320b0r83Branch50_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch50_1_valid : leaf_relativeHlawka320b0r83Branch50_1.Valid model_relativeHlawka320b0r83Branch50 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch50) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320b0r83Branch50_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch50_2_valid : leaf_relativeHlawka320b0r83Branch50_2.Valid model_relativeHlawka320b0r83Branch50 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch50) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320b0r83Branch50_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch50_3_valid : leaf_relativeHlawka320b0r83Branch50_3.Valid model_relativeHlawka320b0r83Branch50 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch50) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320b0r83Branch50_3 (by decide +kernel)

private theorem valid_relativeHlawka320b0r83Branch50 : tree_relativeHlawka320b0r83Branch50.Valid model_relativeHlawka320b0r83Branch50 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) := by
  exact ⟨⟨leaf_relativeHlawka320b0r83Branch50_0_valid,⟨leaf_relativeHlawka320b0r83Branch50_1_valid,leaf_relativeHlawka320b0r83Branch50_2_valid⟩⟩,leaf_relativeHlawka320b0r83Branch50_3_valid⟩

theorem middlePrimal_replay_relativeHlawka320b0r83Branch50 (p : ℝ) (hpa : (2059/640 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r83Branch50.orders model_relativeHlawka320b0r83Branch50.signs := by
    simpa only [model_relativeHlawka320b0r83Branch50,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r83Branch50.orders model_relativeHlawka320b0r83Branch50.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r83Branch50.orders model_relativeHlawka320b0r83Branch50.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r83Branch50.caps j).Valid (2059/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r83Branch40_1_valid
    · exact cap_relativeHlawka320b0r83Branch50_1_valid
    · exact cap_relativeHlawka320b0r83Branch00_1_valid
    · exact cap_relativeHlawka320b0r83Branch00_2_valid
    · exact cap_relativeHlawka320b0r83Branch40_0_valid
  have hExtra : model_relativeHlawka320b0r83Branch50.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r83Branch50.extra.bound := by
    simp only [model_relativeHlawka320b0r83Branch50,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r83Branch50.signs i (model_relativeHlawka320b0r83Branch50.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r83Branch50 p (2059/640 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n128,support_relativeHlawka320b0r83Branch50,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r83Branch50] using hRegion) tree_relativeHlawka320b0r83Branch50 valid_relativeHlawka320b0r83Branch50
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0r83Branch60_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001397/5000000000000:ℚ),(178991/12500000:ℚ),(154521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch60_5_valid : cap_relativeHlawka320b0r83Branch60_5.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch60_5) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(12433407923/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r83Branch60 : ChartReplay 128 38 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n128 (by decide) (103/71:ℚ) 149622175695896239432516160202586745119962445735123622568428723049819179834527270745864003072042172422081312961711297749742445967630106523370634858273633098176969069540526649259131815373452529460978933525579868252133754590993817379997798775383399838992271652585178032518207019687380455898705413593642576450943605070212216633925932419021681995202683911291177577813198201012523347201854078638651307021465586341336328575509559940119692638177838079185935360903746179979870907206907295111019340462155593170896387711613030363657194535882126573176701848034888302548740037123855666068379250104286499690249632576558370399222683823283890402353299526594786494573915963657380918978542300656243278985816466556404699430142529856707487187018617358009610152145764545774818499999474684836018009666998999187343255725540100014549660185534838862982871278447097324230460739095382816111333513060956112737144640932388142339795829345107696974454754612329335411307354927037539047413832596716738692319202602238 j.val
  caps := ![cap_relativeHlawka320b0r83Branch40_1,cap_relativeHlawka320b0r83Branch00_1,cap_relativeHlawka320b0r83Branch50_1,cap_relativeHlawka320b0r83Branch00_2,cap_relativeHlawka320b0r83Branch40_0,cap_relativeHlawka320b0r83Branch60_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r83Branch60_0 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 3483638815472763413179081499194187728637281555825739841216200817712954368535429502794045216243736739293411935686758620209901787933427778862735619275782563578085145504984565846412635856229066438125730226260244025579767568637666350475741756362506496 (-103267624205403348758601/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch60_1 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 3484852628521929304323425838026700998930482269967630924957328973959482529664899513041140325003286369727007992069675102046049212710570810301241926089429271354754561753554274510518482580198212365192200652226275603435835368677164613336316260896915585 (-103303606379768011764363/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch60_2 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 3485170765741785488104542056439838654090467026557234940378870446593664270916324814175903168068907367688535467292614085227378532586840674524910047271582510571282466402547349634606756365226114305617170477197670668876053079501978601861254536524906755 (-51656517866219431324503/12868750000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch60_3 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 3485111066175066327441517245290013625219504278446026443198932397461275405283549877284163937114384952644609187830020060966793782800555308932376092501873244702175434323286837986870188769048775355120207729039837468158222865146960914859176664381178112 (-103311266495968341835149/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch60_4 : ReplayLeaf 38 6 := (decodeReplayLeaf 16 3483469536465734497344740505970391227839182478421348378298411540737705645248015291637545374274122024608472454732545094714898322758384290689193793691622388910082870582791130504681833827185294353115132466512327584051411790172584167232012080350171266 (-51631301896576476877893/12868750000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r83Branch60 : ChartTree 38 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 false
        (.leaf leaf_relativeHlawka320b0r83Branch60_0)
        (.split 0 false
          (.leaf leaf_relativeHlawka320b0r83Branch60_1)
          (.leaf leaf_relativeHlawka320b0r83Branch60_2)))
      (.leaf leaf_relativeHlawka320b0r83Branch60_3))
    (.leaf leaf_relativeHlawka320b0r83Branch60_4)

private theorem support_relativeHlawka320b0r83Branch60 : ∀ j, ((model_relativeHlawka320b0r83Branch60.support j).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r83Branch60_0_valid : leaf_relativeHlawka320b0r83Branch60_0.Valid model_relativeHlawka320b0r83Branch60 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch60) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 false false) leaf_relativeHlawka320b0r83Branch60_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch60_1_valid : leaf_relativeHlawka320b0r83Branch60_1.Valid model_relativeHlawka320b0r83Branch60 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch60) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320b0r83Branch60_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch60_2_valid : leaf_relativeHlawka320b0r83Branch60_2.Valid model_relativeHlawka320b0r83Branch60 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch60) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320b0r83Branch60_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch60_3_valid : leaf_relativeHlawka320b0r83Branch60_3.Valid model_relativeHlawka320b0r83Branch60 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch60) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320b0r83Branch60_3 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch60_4_valid : leaf_relativeHlawka320b0r83Branch60_4.Valid model_relativeHlawka320b0r83Branch60 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch60) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320b0r83Branch60_4 (by decide +kernel)

private theorem valid_relativeHlawka320b0r83Branch60 : tree_relativeHlawka320b0r83Branch60.Valid model_relativeHlawka320b0r83Branch60 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) := by
  exact ⟨⟨⟨leaf_relativeHlawka320b0r83Branch60_0_valid,⟨leaf_relativeHlawka320b0r83Branch60_1_valid,leaf_relativeHlawka320b0r83Branch60_2_valid⟩⟩,leaf_relativeHlawka320b0r83Branch60_3_valid⟩,leaf_relativeHlawka320b0r83Branch60_4_valid⟩

theorem middlePrimal_replay_relativeHlawka320b0r83Branch60 (p : ℝ) (hpa : (2059/640 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r83Branch60.orders model_relativeHlawka320b0r83Branch60.signs := by
    simpa only [model_relativeHlawka320b0r83Branch60,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r83Branch60.orders model_relativeHlawka320b0r83Branch60.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r83Branch60.orders model_relativeHlawka320b0r83Branch60.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r83Branch60.caps j).Valid (2059/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r83Branch40_1_valid
    · exact cap_relativeHlawka320b0r83Branch00_1_valid
    · exact cap_relativeHlawka320b0r83Branch50_1_valid
    · exact cap_relativeHlawka320b0r83Branch00_2_valid
    · exact cap_relativeHlawka320b0r83Branch40_0_valid
    · exact cap_relativeHlawka320b0r83Branch60_5_valid
  have hExtra : model_relativeHlawka320b0r83Branch60.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r83Branch60.extra.bound := by
    simp only [model_relativeHlawka320b0r83Branch60,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r83Branch60.signs i (model_relativeHlawka320b0r83Branch60.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r83Branch60 p (2059/640 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n128,support_relativeHlawka320b0r83Branch60,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r83Branch60] using hRegion) tree_relativeHlawka320b0r83Branch60 valid_relativeHlawka320b0r83Branch60
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0r83Branch70_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(994390675673/1000000000000:ℚ),(7977/312500:ℚ),(7977/312500:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch70_2_valid : cap_relativeHlawka320b0r83Branch70_2.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch70_2) (p:=(2059/640:ℚ)) (caps:=![⟨(12433407923/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(14453403749/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r83Branch70_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2492981967717/2500000000000:ℚ),(2554813/100000000:ℚ),(1430709/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch70_3_valid : cap_relativeHlawka320b0r83Branch70_3.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch70_3) (p:=(2059/640:ℚ)) (caps:=![⟨(12433407923/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12433407923/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(14453403749/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r83Branch70 : ChartReplay 128 44 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n128 (by decide) (103/71:ℚ) 70943348847437080263471180121666914798494092499209265221470792352298503594357247886105104318641720739192823335520401535071057548180088381216205538958330426916273574888537177731401669735269721596084293822473031576156757702335316690890129181302473876528645483119326490450306278527747049670300656007708389101696132123016016568077725138518194752361505900956587970452432858616336635323119418188420612541699480351118810726948302551136851804372641333756487601380959401656300233207475487172865496108598448269555673319196267856376203531853259485199285685872523780253271230229593761811449606855557361671502044447100434183602796712127399608294577930152404671625566772069660776730727507117867522054254171548366220846038383105646548105506503653715747114588912981291961629325925867196151691603314362148517819170827355196186686864936932937982669376784875692062869878538084887464211601668938182744796860324174028630677726191944985450186015630824880744880411439440805234873364610307622373205774028675435248861499983903566993907975868512380475831545167940707266323106987989947637256439187943914523576539093137049295595607947411835035682096361856810300133442 j.val
  caps := ![cap_relativeHlawka320b0r83Branch50_1,cap_relativeHlawka320b0r83Branch40_1,cap_relativeHlawka320b0r83Branch70_2,cap_relativeHlawka320b0r83Branch70_3]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r83Branch70_0 : ReplayLeaf 44 4 := (decodeReplayLeaf 16 3484490341753386532500380453626199645975708340455228045099078713594047736411170023956604637364412322514746276114044041877258707244348170201440958246756768931596843187799447995131119623360194550488690577706226572521660154214166420862522511250825344 (-103292866318502994138369/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch70_1 : ReplayLeaf 44 4 := (decodeReplayLeaf 16 3482577012315121094516106682930777177695923117023684033176505195429127088361725707870858286034722286012442168771466550141949658301409309880118394193590452814250715812336313010318830061877978990745380240425149500125699113323942387118953275568238720 (-82588917721271125647/20590000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch70_2 : ReplayLeaf 44 4 := (decodeReplayLeaf 16 3484883806698789445368251977985170416248331688754779215178848565006298200055773097079499285348339697956772166660611207856862807184067998015391281287421735969139051527891198381466238732124387368801343520930939299488681302221665555510466026598068352 (-25826132269760773785567/6434375000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch70_3 : ReplayLeaf 44 4 := (decodeReplayLeaf 16 3484456350507937688178986269083921306396282514457983530781103795380527074367478559782491487814529480078732191546575873049731904419192715398927088800383369840839778575642979661828385812667332122167505910027601841909126415520428274277536123217064064 (-103291858848373060543137/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch70_4 : ReplayLeaf 44 4 := (decodeReplayLeaf 16 3484230497565955791321441446555642154505204755899792557611272487527826783777045911012258348980519777762670787401675823649328875649301087124481168538736206902442263880328809823384056381588222863797254330750845281759971027909330897342552903843287168 (-6455322767830169992173/1608593750000000000000:ℚ) true)

private def tree_relativeHlawka320b0r83Branch70 : ChartTree 44 4 :=
  .split 1 false
    (.split 2 false
      (.split 0 true
        (.leaf leaf_relativeHlawka320b0r83Branch70_0)
        (.leaf leaf_relativeHlawka320b0r83Branch70_1))
      (.leaf leaf_relativeHlawka320b0r83Branch70_2))
    (.split 2 false
      (.leaf leaf_relativeHlawka320b0r83Branch70_3)
      (.leaf leaf_relativeHlawka320b0r83Branch70_4))

private theorem support_relativeHlawka320b0r83Branch70 : ∀ j, ((model_relativeHlawka320b0r83Branch70.support j).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r83Branch70_0_valid : leaf_relativeHlawka320b0r83Branch70_0.Valid model_relativeHlawka320b0r83Branch70 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch70) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320b0r83Branch70_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch70_1_valid : leaf_relativeHlawka320b0r83Branch70_1.Valid model_relativeHlawka320b0r83Branch70 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch70) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320b0r83Branch70_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch70_2_valid : leaf_relativeHlawka320b0r83Branch70_2.Valid model_relativeHlawka320b0r83Branch70 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch70) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320b0r83Branch70_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch70_3_valid : leaf_relativeHlawka320b0r83Branch70_3.Valid model_relativeHlawka320b0r83Branch70 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch70) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320b0r83Branch70_3 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch70_4_valid : leaf_relativeHlawka320b0r83Branch70_4.Valid model_relativeHlawka320b0r83Branch70 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch70) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320b0r83Branch70_4 (by decide +kernel)

private theorem valid_relativeHlawka320b0r83Branch70 : tree_relativeHlawka320b0r83Branch70.Valid model_relativeHlawka320b0r83Branch70 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true) := by
  exact ⟨⟨⟨leaf_relativeHlawka320b0r83Branch70_0_valid,leaf_relativeHlawka320b0r83Branch70_1_valid⟩,leaf_relativeHlawka320b0r83Branch70_2_valid⟩,⟨leaf_relativeHlawka320b0r83Branch70_3_valid,leaf_relativeHlawka320b0r83Branch70_4_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r83Branch70 (p : ℝ) (hpa : (2059/640 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r83Branch70.orders model_relativeHlawka320b0r83Branch70.signs := by
    simpa only [model_relativeHlawka320b0r83Branch70,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r83Branch70.orders model_relativeHlawka320b0r83Branch70.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r83Branch70.orders model_relativeHlawka320b0r83Branch70.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r83Branch70.caps j).Valid (2059/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r83Branch50_1_valid
    · exact cap_relativeHlawka320b0r83Branch40_1_valid
    · exact cap_relativeHlawka320b0r83Branch70_2_valid
    · exact cap_relativeHlawka320b0r83Branch70_3_valid
  have hExtra : model_relativeHlawka320b0r83Branch70.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r83Branch70.extra.bound := by
    simp only [model_relativeHlawka320b0r83Branch70,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r83Branch70.signs i (model_relativeHlawka320b0r83Branch70.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r83Branch70 p (2059/640 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n128,support_relativeHlawka320b0r83Branch70,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r83Branch70] using hRegion) tree_relativeHlawka320b0r83Branch70 valid_relativeHlawka320b0r83Branch70
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0r83Branch80_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(178991/12500000:ℚ),(178991/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch80_0_valid : cap_relativeHlawka320b0r83Branch80_0.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch80_0) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(14453403749/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r83Branch80_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2492981967717/2500000000000:ℚ),(1430709/100000000:ℚ),(2554813/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r83Branch80_2_valid : cap_relativeHlawka320b0r83Branch80_2.Valid (2059/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r83Branch80_2) (p:=(2059/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(14453403749/1250000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(12433407923/10000000000000:ℚ)⟩,⟨(14453403749/1250000000000:ℚ),(14453403749/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r83Branch80 : ChartReplay 128 8 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n128 (by decide) (103/71:ℚ) 309198739861400285230386751362655614440197555876244220564158075867243847895834340056718595019917670012957668980824405317164658083025008599179970847033765596706003253201540089095554036030941885173473405227074 j.val
  caps := ![cap_relativeHlawka320b0r83Branch80_0,cap_relativeHlawka320b0r83Branch60_5,cap_relativeHlawka320b0r83Branch80_2]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r83Branch80_0 : ReplayLeaf 8 3 := (decodeReplayLeaf 16 3485160373016165914414077869425781681953131690934588801992508195627561794389806418379130663727583833750850666760472951613040599645859191036465825153121159075802165867426373299077531489629677780112847937697723793827943942560903299020719717150540032 (-206625453426868795249773/51475000000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r83Branch80 : ChartTree 8 3 :=
  .leaf leaf_relativeHlawka320b0r83Branch80_0

private theorem support_relativeHlawka320b0r83Branch80 : ∀ j, ((model_relativeHlawka320b0r83Branch80.support j).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r83Branch80_0_valid : leaf_relativeHlawka320b0r83Branch80_0.Valid model_relativeHlawka320b0r83Branch80 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch80) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320b0r83Branch80_0 (by decide +kernel)

private theorem valid_relativeHlawka320b0r83Branch80 : tree_relativeHlawka320b0r83Branch80.Valid model_relativeHlawka320b0r83Branch80 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) := by
  exact leaf_relativeHlawka320b0r83Branch80_0_valid

theorem middlePrimal_replay_relativeHlawka320b0r83Branch80 (p : ℝ) (hpa : (2059/640 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r83Branch80.orders model_relativeHlawka320b0r83Branch80.signs := by
    simpa only [model_relativeHlawka320b0r83Branch80,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r83Branch80.orders model_relativeHlawka320b0r83Branch80.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r83Branch80.orders model_relativeHlawka320b0r83Branch80.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r83Branch80.caps j).Valid (2059/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r83Branch80_0_valid
    · exact cap_relativeHlawka320b0r83Branch60_5_valid
    · exact cap_relativeHlawka320b0r83Branch80_2_valid
  have hExtra : model_relativeHlawka320b0r83Branch80.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r83Branch80.extra.bound := by
    simp only [model_relativeHlawka320b0r83Branch80,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r83Branch80.signs i (model_relativeHlawka320b0r83Branch80.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r83Branch80 p (2059/640 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n128,support_relativeHlawka320b0r83Branch80,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r83Branch80] using hRegion) tree_relativeHlawka320b0r83Branch80 valid_relativeHlawka320b0r83Branch80
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def model_relativeHlawka320b0r83Branch90 : ChartReplay 128 31 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n128 (by decide) (103/71:ℚ) 20332734362988492237831395136669294532632245267480090076359352843024953453603227379739299725979365903750336657673535390871063129990130064687912086594681507296722990219084783576188251678039139368004815107652980781747704046574858866628616838752584306852346818589472838369269855919757620207293602621174273513744708920232812553680457553990990029609476693970220263193027510056253855854579072650064126032407812666459237885367659378725269844709635417567652893212995172556842496025966667680407703767421985605561462421949056642767328252645427010507813858270702372934650847396189554388301238724201026436702623444908574668825667046581860151603728993588921719436796272503916095112524436006260023637094700608841701429122873538604274773531691679261632760007131735241396826938260020601601454679497338532146680818060981 j.val
  caps := ![cap_relativeHlawka320b0r83Branch40_1,cap_relativeHlawka320b0r83Branch80_2,cap_relativeHlawka320b0r83Branch60_5,cap_relativeHlawka320b0r83Branch50_1,cap_relativeHlawka320b0r83Branch80_0]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r83Branch90_0 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3483993314208823359979484123964690170384587130417606809925760788591350720971165798286781804008249847731619911243119465999808311200982225862205765352389727796159053831909710355883695522704814360594877038664593508689624401220100445660474533650809088 (-51639066005513127816759/12868750000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch90_1 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3483785537837217824471704894548853941927125841531263709414368249960324105342370775894214137539897990408543306330167384314497413097344492923550541109125515417078230435937582782582736318856646317065370683515514347441879190458604855212357477609160963 (-25817993134726793779317/6434375000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch90_2 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3464948605439783479929368094554552054694912194200520274458869220917099180852316888193563232322447415550478034059632253342585873511256277523550040998946836028301440517632664800375255760202982414648796180955359082427311652984736587373797447242166402 (-102713579845102265410149/25737500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r83Branch90_3 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3482452534030063302619981650164263725934657991664603465146075333494825066281053148370448527631055696311487768703261238969537920894267960279115625102244461989124218761072431406550617748760997932623383055069877870691594248522998215076147564839489666 (-206464912827211094254299/51475000000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r83Branch90 : ChartTree 31 5 :=
  .split 0 true
    (.split 2 true
      (.split 0 false
        (.leaf leaf_relativeHlawka320b0r83Branch90_0)
        (.leaf leaf_relativeHlawka320b0r83Branch90_1))
      (.leaf leaf_relativeHlawka320b0r83Branch90_2))
    (.leaf leaf_relativeHlawka320b0r83Branch90_3)

private theorem support_relativeHlawka320b0r83Branch90 : ∀ j, ((model_relativeHlawka320b0r83Branch90.support j).witness).Valid supportGridRelative103d32n128 (103/71:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r83Branch90_0_valid : leaf_relativeHlawka320b0r83Branch90_0.Valid model_relativeHlawka320b0r83Branch90 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch90) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320b0r83Branch90_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch90_1_valid : leaf_relativeHlawka320b0r83Branch90_1.Valid model_relativeHlawka320b0r83Branch90 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch90) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320b0r83Branch90_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch90_2_valid : leaf_relativeHlawka320b0r83Branch90_2.Valid model_relativeHlawka320b0r83Branch90 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch90) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320b0r83Branch90_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r83Branch90_3_valid : leaf_relativeHlawka320b0r83Branch90_3.Valid model_relativeHlawka320b0r83Branch90 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r83Branch90) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320b0r83Branch90_3 (by decide +kernel)

private theorem valid_relativeHlawka320b0r83Branch90 : tree_relativeHlawka320b0r83Branch90.Valid model_relativeHlawka320b0r83Branch90 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) := by
  exact ⟨⟨⟨leaf_relativeHlawka320b0r83Branch90_0_valid,leaf_relativeHlawka320b0r83Branch90_1_valid⟩,leaf_relativeHlawka320b0r83Branch90_2_valid⟩,leaf_relativeHlawka320b0r83Branch90_3_valid⟩

theorem middlePrimal_replay_relativeHlawka320b0r83Branch90 (p : ℝ) (hpa : (2059/640 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : ((tailRatioRanges (1/4:ℚ)).bisect 1 true true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r83Branch90.orders model_relativeHlawka320b0r83Branch90.signs := by
    simpa only [model_relativeHlawka320b0r83Branch90,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r83Branch90.orders model_relativeHlawka320b0r83Branch90.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r83Branch90.orders model_relativeHlawka320b0r83Branch90.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r83Branch90.caps j).Valid (2059/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r83Branch40_1_valid
    · exact cap_relativeHlawka320b0r83Branch80_2_valid
    · exact cap_relativeHlawka320b0r83Branch60_5_valid
    · exact cap_relativeHlawka320b0r83Branch50_1_valid
    · exact cap_relativeHlawka320b0r83Branch80_0_valid
  have hExtra : model_relativeHlawka320b0r83Branch90.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r83Branch90.extra.bound := by
    simp only [model_relativeHlawka320b0r83Branch90,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r83Branch90.signs i (model_relativeHlawka320b0r83Branch90.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r83Branch90 p (2059/640 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n128,support_relativeHlawka320b0r83Branch90,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r83Branch90] using hRegion) tree_relativeHlawka320b0r83Branch90 valid_relativeHlawka320b0r83Branch90
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000

private theorem expandRegion0 (X : Matrix3) :
    ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false) j
      a.loM=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/8:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion1 (X : Matrix3) :
    (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) j
      a.loM=((![(0:ℚ),(0:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion2 (X : Matrix3) :
    ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) j
      a.loM=((![(0:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion3 (X : Matrix3) :
    (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(1/8:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) j
      a.loM=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(1/8:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion4 (X : Matrix3) :
    ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/4:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) j
      a.loM=((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/4:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion5 (X : Matrix3) :
    (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) j
      a.loM=((![(0:ℚ),(0:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion6 (X : Matrix3) :
    ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(1/8:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true) j
      a.loM=((![(1/8:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion7 (X : Matrix3) :
    (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) j
      a.loM=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion8 (X : Matrix3) :
    ((tailRatioRanges (1/4:ℚ)).bisect 1 true true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) j
      a.loM=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H
theorem solution (p : ℝ) (ha : (2059/640 : ℝ)≤p) (hb : p≤(103/32 : ℝ))
    (i : Fin 9) (X : Fin 3 → Fin 3 → ℝ) :
    let R : Fin 9 → Prop := ![(∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(1/8:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/4:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(1/8:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0))]
    OrderedChart p (120351659/102950000 : ℝ) (295489101/128687500 : ℝ) (709413/1000000 : ℝ) X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) →
    ((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) → R i → False := by
  intro R h he hr
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320b0r83Branch00 p ha hb X h he ((expandRegion0 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r83Branch10 p ha hb X h he ((expandRegion1 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r83Branch20 p ha hb X h he ((expandRegion2 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r83Branch40 p ha hb X h he ((expandRegion3 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r83Branch50 p ha hb X h he ((expandRegion4 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r83Branch60 p ha hb X h he ((expandRegion5 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r83Branch70 p ha hb X h he ((expandRegion6 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r83Branch80 p ha hb X h he ((expandRegion7 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r83Branch90 p ha hb X h he ((expandRegion8 X).mpr hr)

#print axioms solution
