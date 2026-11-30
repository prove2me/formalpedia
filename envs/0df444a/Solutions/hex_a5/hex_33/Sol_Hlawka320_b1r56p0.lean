-- Prove2me | solution 1 for Hlawka320.b1r56p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:18:46.877414+00:00
-- url     : https://prove2.me/submissions/bf768465-99e3-432b-b905-64396bcb559c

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

def gridExponentsRelative2081d640n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226426949747, 10226426949750), (10454406389127, 10454406389130), (10683925197681, 10683925197684),
  (10914970560682, 10914970560685), (11147529957605, 11147529957608), (11381591151186, 11381591151189), (11617142177053, 11617142177056),
  (11854171333864, 11854171333867), (12092667173945, 12092667173948), (12332618494374, 12332618494377), (12574014328506, 12574014328509),
  (12816843937896, 12816843937899), (13061096804596, 13061096804599), (13306762623822, 13306762623825), (13553831296941, 13553831296944),
  (13802292924786, 13802292924789), (14052137801263, 14052137801266), (14303356407244, 14303356407247), (14555939404719, 14555939404722),
  (14809877631207, 14809877631210), (15065162094398, 15065162094401), (15321783967022, 15321783967025), (15579734581934, 15579734581937),
  (15839005427395, 15839005427398), (16099588142545, 16099588142548), (16361474513062, 16361474513065), (16624656466989, 16624656466992),
  (16889126070725, 16889126070728), (17154875525170, 17154875525173), (17421897162022, 17421897162025), (17690183440213, 17690183440216),
  (17959726942472, 17959726942475), (18230520372027, 18230520372030), (18502556549419, 18502556549422), (18775828409437, 18775828409440),
  (19050328998162, 19050328998165), (19326051470113, 19326051470116), (19602989085500, 19602989085503), (19881135207569, 19881135207572),
  (20160483300036, 20160483300039), (20441026924618, 20441026924621), (20722759738640, 20722759738643), (21005675492723, 21005675492726),
  (21289768028551, 21289768028554), (21575031276716, 21575031276719), (21861459254621, 21861459254624), (22149046064466, 22149046064469),
  (22437785891288, 22437785891291), (22727673001067, 22727673001070), (23018701738891, 23018701738894), (23310866527181, 23310866527184),
  (23604161863966, 23604161863969), (23898582321217, 23898582321220), (24194122543225, 24194122543228), (24490777245035, 24490777245038),
  (24788541210920, 24788541210923), (25087409292908, 25087409292911), (25387376409344, 25387376409347), (25688437543499, 25688437543502),
  (25990587742222, 25990587742225), (26293822114621, 26293822114624), (26598135830794, 26598135830797), (26903524120582, 26903524120585),
  (27209982272375, 27209982272378)
]

def supportGridRelative2081d640n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative2081d640n64[i.val]!⟩

theorem supportGridValidRelative2081d640n64 : supportGridRelative2081d640n64.Valid (2081/1441:ℚ) (2081/1441:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (13/4 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (475452570611/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (51394582311/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2475452570611/2000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2475452570611/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(13/4:ℚ)) ⟨2475452570611, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14021889487007/10000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14021889487007/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(13/4:ℚ)) ⟨14021889487007, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (13/4 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118099/100000:ℚ),(113283/50000:ℚ),(71317/100000:ℚ),(475452570611/2000000000000:ℚ),(51394582311/312500000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560000_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(30047/50000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560000_0_valid : cap_relativeHlawka320Band1BoxCap560000_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560000_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560000_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560000_1_valid : cap_relativeHlawka320Band1BoxCap560000_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560000_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560000_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999717926783/1000000000000:ℚ),(511411/100000000:ℚ),(8929/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560000_2_valid : cap_relativeHlawka320Band1BoxCap560000_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560000_2) (p:=(13/4:ℚ)) (caps:=![⟨(610351563/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560000_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(285523/100000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560000_3_valid : cap_relativeHlawka320Band1BoxCap560000_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560000_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560000_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(35719/12500000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560000_4_valid : cap_relativeHlawka320Band1BoxCap560000_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560000_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560000_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973277506957/10000000000000:ℚ),(9467/390625:ℚ),(285523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560000_5_valid : cap_relativeHlawka320Band1BoxCap560000_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560000_5) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560000_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(35719/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560000_6_valid : cap_relativeHlawka320Band1BoxCap560000_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560000_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560000_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(135357/10000000:ℚ),(9467/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560000_7_valid : cap_relativeHlawka320Band1BoxCap560000_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560000_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560000_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493319376779/2500000000000:ℚ),(9467/390625:ℚ),(135357/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560000_8_valid : cap_relativeHlawka320Band1BoxCap560000_8.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560000_8) (p:=(13/4:ℚ)) (caps:=![⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560000_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006957/10000000000000:ℚ),(338663/25000000:ℚ),(338663/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560000_9_valid : cap_relativeHlawka320Band1BoxCap560000_9.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560000_9) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110485434561/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560000 : ChartReplay 64 56 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2081d640n64 (by decide) (2081/1441:ℚ) 2925030231025480300651887422136638684361363204057581581854686289977888225922852868149130563862230411154198348047021881802655457094918951343421131967616793865550032890108737248454899075681090804465203011869246070210282624173362412626121032991366745686759301927974907246056698947947538435778130289098834963870908008568677623393045200841652454459630992385426964277372832028244197446862004126381761852797730750667194573287682267771974487164704507488276725089608776116325277767960337307809390219425703481611075205117771178042780597632463627660818589801189414104505698416198859518244882075739373140730267727836283911423312905979437357605763178691868190442933257496655892503614475731805352621621311859161957113368044341766428084579790527378463548191412987296848075997834892127662749709220919058627936260245896209107228842279995072709909100700489865899344826716108846695856993924598092285222995414396765933046483704151680925351184957924540065851899936491313077669612838280418295785954755243646293512097296782163613692686154122437851994051223835114366792666005715671331465557163024295072836225518008601622250238226103685891719672232810808307417586931714765971693692205372464683638660679089523757974151044445903802498614227000879991063802627700938624658665879673048721207293861418873865888236480446749727217752873608252150839711379326749221670418468059008798812395511113392148136851464762348438117509149300640141428367998720261867639554083163346051135519713763 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560000_0,cap_relativeHlawka320Band1BoxCap560000_1,cap_relativeHlawka320Band1BoxCap560000_2,cap_relativeHlawka320Band1BoxCap560000_3,cap_relativeHlawka320Band1BoxCap560000_4,cap_relativeHlawka320Band1BoxCap560000_5,cap_relativeHlawka320Band1BoxCap560000_6,cap_relativeHlawka320Band1BoxCap560000_7,cap_relativeHlawka320Band1BoxCap560000_8,cap_relativeHlawka320Band1BoxCap560000_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560000_0 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 3547068094390081919713725439151037616988544277011047401995230141100474879977765160260255807138982635171877122863161412489538287288432869453739040568915279174929167851061510661842323811767459478473305280472173146891994927436304585504003224140157057 (-10213491638494287/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560000_1 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 3547431527223605117759288782678294210089202128516583992592256359628660051275514744609039734405435764806956493649874600110021231201764563197346096071906367840897087471508670710159545779722056780989289519662023015886363116240294746535169797250056450 (-510726907500736983/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560000_2 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 3539987470517235694349976651771377911392643670535011493561574032175286197279971969260107077460327773436467399084200114319782914938081978824375056153256962372961666317997612380545153015259498501546004688434645410528515088736959296636394429909008641 (-407724135908133777/100000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560000_3 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 3542716121001509788645997733861402403272306638335705939712506318457445564739833671678480170004236901449950261288875487321820299921720702797365271520814517934617744210219550499348244032401036234214508978220338309831371272295272665739905056244990209 (-510048027932783031/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560000_4 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 3547479193108027243894162476376916217004148940034760100094521708136522862290780993236098525671934092684437293818477818789803051083214228198979034884665079641707042859071285388710257176131405042374743544644684736703776048964757702902198213873135744 (-40858701526459713/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560000_5 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 3544721057497433546714770702554687797507744775033161093786848026962525940084088383832606135239396307373748335546088118161246822185797324991845535505565161009804609449197128191238896977045308414232402930148644780371922167280383829963904561885446406 (-2041346692406632221/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560000_6 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 3547364274046786044867462508387860672914822724186631859341268475233011884612272627017898048783811727432235815434481023575858312492667767170500744457772144318068151764799056303220563234763958113402362492142440418260558072019851894455042401861075206 (-1021434435518098029/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560000_7 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 3547094610166224885971175391837167275923039761855219242306179593125999357725925262183060209137947360600208894181176955851729304721787144004882913572766434342273589967802739381242645762553166390128182756721801792354800765743310879643874045748129922 (-1021356789719594649/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560000_8 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 3543473201108955092277991617705220051995031889968785426471100776401707672534891886131877768159280811760224434175705645789934909059766367480741731947241940002080689676167761305845386100354917024224738967239335580042677150307243338984324019797364866 (-81625123680287097/20000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560000_9 : ReplayLeaf 56 10 := (decodeReplayLeaf 16 3540314489740692388038408226451848291229314986227865005777170127711476378826866144650569088340990229282396198768616454662086424896641093548424658458117865178576277097299075912936224195398882264817089262497856024476095580721298770911523818788192386 (-1019404502553960951/250000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560000 : ChartTree 56 10 :=
  .split 0 true
    (.split 1 false
      (.split 2 true
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560000_0)
                (.leaf leaf_relativeHlawka320Band1BoxCap560000_1))
              (.leaf leaf_relativeHlawka320Band1BoxCap560000_2))
            (.leaf leaf_relativeHlawka320Band1BoxCap560000_3))
          (.leaf leaf_relativeHlawka320Band1BoxCap560000_4))
        (.leaf leaf_relativeHlawka320Band1BoxCap560000_5))
      (.leaf leaf_relativeHlawka320Band1BoxCap560000_6))
    (.split 2 true
      (.split 1 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560000_7)
        (.leaf leaf_relativeHlawka320Band1BoxCap560000_8))
      (.leaf leaf_relativeHlawka320Band1BoxCap560000_9))

private theorem support_relativeHlawka320Band1BoxCap560000 : ∀ j, ((model_relativeHlawka320Band1BoxCap560000.support j).witness).Valid supportGridRelative2081d640n64 (2081/1441:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap560000_0_valid : leaf_relativeHlawka320Band1BoxCap560000_0.Valid model_relativeHlawka320Band1BoxCap560000 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560000) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560000_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560000_1_valid : leaf_relativeHlawka320Band1BoxCap560000_1.Valid model_relativeHlawka320Band1BoxCap560000 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560000) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560000_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560000_2_valid : leaf_relativeHlawka320Band1BoxCap560000_2.Valid model_relativeHlawka320Band1BoxCap560000 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560000_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560000_3_valid : leaf_relativeHlawka320Band1BoxCap560000_3.Valid model_relativeHlawka320Band1BoxCap560000 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560000_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560000_4_valid : leaf_relativeHlawka320Band1BoxCap560000_4.Valid model_relativeHlawka320Band1BoxCap560000 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560000) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560000_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560000_5_valid : leaf_relativeHlawka320Band1BoxCap560000_5.Valid model_relativeHlawka320Band1BoxCap560000 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560000_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560000_6_valid : leaf_relativeHlawka320Band1BoxCap560000_6.Valid model_relativeHlawka320Band1BoxCap560000 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560000_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560000_7_valid : leaf_relativeHlawka320Band1BoxCap560000_7.Valid model_relativeHlawka320Band1BoxCap560000 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560000_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560000_8_valid : leaf_relativeHlawka320Band1BoxCap560000_8.Valid model_relativeHlawka320Band1BoxCap560000 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560000_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560000_9_valid : leaf_relativeHlawka320Band1BoxCap560000_9.Valid model_relativeHlawka320Band1BoxCap560000 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560000_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560000 : tree_relativeHlawka320Band1BoxCap560000.Valid model_relativeHlawka320Band1BoxCap560000 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560000_0_valid,leaf_relativeHlawka320Band1BoxCap560000_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560000_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560000_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560000_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560000_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560000_6_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560000_7_valid,leaf_relativeHlawka320Band1BoxCap560000_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560000_9_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560000 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(2081/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560000.orders model_relativeHlawka320Band1BoxCap560000.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560000,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560000.orders model_relativeHlawka320Band1BoxCap560000.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560000.orders model_relativeHlawka320Band1BoxCap560000.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560000.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560000_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_9_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560000.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560000.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560000,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560000.signs i (model_relativeHlawka320Band1BoxCap560000.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560000 p (13/4 : ℝ) (2081/640:ℚ) (2081/1441:ℚ) supportGridRelative2081d640n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2081d640n64,support_relativeHlawka320Band1BoxCap560000,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560000 valid_relativeHlawka320Band1BoxCap560000
private def model_relativeHlawka320Band1BoxCap560001 : ChartReplay 64 105 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2081d640n64 (by decide) (2081/1441:ℚ) 1131418700551618058163796051400642143697496660522580464217046672756248979143015968537193764899575768741038570841051115643450086496475743183491533897827266062232585283582001716693045240695365825685675526914336715548816060761598094575921680085069991927915272749671550676166658142898085961649535678010661071894357918247272617548476792488207368762744688501347768138299947739622536172624400154012841065893004732280088820755651172781671122675335368150141593530593417099223903639711845908260454103158435439403499852906699026094708082698065319485365840927946691376955959020044320378210852527505760025667476650205488654103145247666874841914374103179169732589756797412211463172841785114439450888858170097406651048836375153824951372169824182213466449542222513009662694527939383014372211993045337022441895513056693626179414074244881095329855125510512903967659637804742119057364384381189519939954497875839811896612170951916748813930383254899685776032198714279793298388513764863330507185456059435609228320362798908368143514639902349710234118721602121915813995114283913498538481679106199305587631739007958957558680759619461232207940419140203998108516864083910683849893482031707040816633766464556343665839083378396451259797782405857537964496491216108569877573352028628422896755747563709946671313760499369727011422143462857681227836712976407564700251340435651932339698174884184100123006677721605920278529167699286137631379496309372936658954873783438519562013562412984465848313069575724867767223952408959502272188850639829106695990139067216614210737962645631434175463733967875887750917695754733498660388681665237559759645673790889567604629645517680919269868616165863318876828069605186167818705272856640713058235262150390470213723133328002808306025869379929772484104629323884557882186764782483557911288491381557050152822526765280803693687699320612593458069828561598123734519566019768554583963268950427417067595423220703870646223351028129926355398047408261923882134626190084344242011357686524809937836223359395611129548532682072278709086087781385416397823117882079265425309198593141796202931168104666139387559876000989426243445536411861355452515250759208726994164132768515579835583596537380563512166666707470178376304252847733040187612936967554672215877283165486342117252133053093188076614833572627285994878723024619644744667257754792912951434871968735464046633185262653340945364956190421794859034375679029632858108335187152247766007852050141653129405895891622939311856755343123035140995094445962155354953231871140774871849595241896100606345373026832757541450974486035322595101312381191460120477114027151315426900277803633085195615706618467970227640012240000917226674314367417679153154995141226037442540342060189729207853306458884659728399 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560000_0,cap_relativeHlawka320Band1BoxCap560000_1,cap_relativeHlawka320Band1BoxCap560000_2,cap_relativeHlawka320Band1BoxCap560000_3,cap_relativeHlawka320Band1BoxCap560000_4,cap_relativeHlawka320Band1BoxCap560000_5,cap_relativeHlawka320Band1BoxCap560000_6,cap_relativeHlawka320Band1BoxCap560000_8,cap_relativeHlawka320Band1BoxCap560000_7,cap_relativeHlawka320Band1BoxCap560000_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560001_0 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3547345858866301336199711994722237639833454947337009678521431948822927523957457481109164177770632296637509720430100412078120973401942224388995291059954352582900837287186447303295001895468046666097652898164434268751756225803713362007884718912909441 (-31919660297253351/7812500000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_1 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3547301787458409104502485233255447305853155739503647776903016955333115105038838847688831833742635315399007120498121196677698159218866280691779787064847007612467553134562627624195305244111637708546003743946428968440516790211560715704518863617229058 (-204283290200676591/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_2 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3547134800581341604547125582592244030832651707500570362096573308679637054225466809874823558095390064781656005881124731175072062285102694691208813214121268501970545528563218647520851907273357194174311601672672526383636453316415030090276196124426498 (-255342093328929759/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_3 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3547427724371623597190128559144650367406921683160496433678681953552834314207784090838895565716116368943163764893464809374627455186876925605834524077759124380179885707916931538293168385599707836648666045758159331496364640803193794575519328137085186 (-102145268928897699/25000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_4 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3542048355821760821850688251280161473843591850848137550747328082354286616730177099865722179030456765262978886578236099852974436026279454979463041414204618192671007473103860916749591379396936863419343106384886248210409156011695717100508341604679937 (-1019903770563764241/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_5 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3547512793649505385183033189899315639291456340446498962642273118964265882741100000430148742077765635678647386554231717832218157115845324193665603536120140329889497607538937296406393413754232656116185065134876667932598928374458944868508338080678145 (-2042954456348661747/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_6 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3546278950510109277289329470230034169821587641725558573031399359561269889379880947407235665610543327407604621959781045602416683103342496675667493218416581522344915625089261131215300304976533214299601451043431352052561839508796461222466627047301248 (-127640240401313727/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_7 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3545221705565458754429317436957118577982769843450011447200737458826588029347858091026617913509819190338916230887126849189440617223401446603162702470408460460926204920827214467088279219145849045357669260647510376322118987441920004601893419181322368 (-1020817520296772037/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_8 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3543512401740679822600496320053022030424028443334494316106548112252421690832442226352055449432219601011872128452716460731066676193105695468652895663276643216033163994469521013091234357832463892464934470835257238542193961209967916829203738497614085 (-1020325320138571479/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_9 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3546177080961487681152881086085018024803000149463559366083269627795650223258128139395728220664918538294041454126229234475030740902387257061293297255803007633205376903702078212294850481416822154126016518874352858018298783519485020247211425357070593 (-2042185184771826753/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_10 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3546025201304620479443813684352954568634938251897618748886881896152794023340002865164774355534826686513993293829377985896993185453747757384029072365085738694754010668592672426862218543600529336928400682969993692839176703030455852143618401616756997 (-255262219697002599/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_11 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3546414081990100594541142005130159607806254179956859965515579884105215536970352162910611826994372174618254080849850390234567269935000092503936354075928511805356080976497729867867904655126107469579155136135418915965360770791841183903499332424478850 (-510580429328305971/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_12 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3544653517804368957291783817734927843971260600154834366907760821716912948884920946349749931401978188461144386115028433843044015560306239932691215516462267260443373258580029073181271393623997977859606723812784986194693765991581491289933722526748802 (-1020653892783715149/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_13 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3544212907913171603142438214839447299487156972494617697257444184762644698152918573847764874916677496081464812949294322528246891840372388760996301885839834784487708564154007446271368352448728459472011640996777515369512166756962394721934013461442690 (-40821080887760649/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560001_14 : ReplayLeaf 105 10 := (decodeReplayLeaf 16 3545592040835796624380668967773949842467185716042410515157088525334642455936804965878152991588556582045945010567119155862223055637066853829636459209616586447793019087622078343215400190803679903951306903716403418720971720375774094561053940029554953 (-2041848259756922271/500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560001 : ChartTree 105 10 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560001_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560001_1)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band1BoxCap560001_2)
                    (.leaf leaf_relativeHlawka320Band1BoxCap560001_3))))
              (.leaf leaf_relativeHlawka320Band1BoxCap560001_4))
            (.leaf leaf_relativeHlawka320Band1BoxCap560001_5))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560001_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560001_7))
            (.leaf leaf_relativeHlawka320Band1BoxCap560001_8)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560001_9)
          (.leaf leaf_relativeHlawka320Band1BoxCap560001_10)))
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560001_11)
          (.leaf leaf_relativeHlawka320Band1BoxCap560001_12))
        (.leaf leaf_relativeHlawka320Band1BoxCap560001_13)))
    (.leaf leaf_relativeHlawka320Band1BoxCap560001_14)

private def supportIndex_relativeHlawka320Band1BoxCap560001 {n : ℕ} (start : ℕ) (h : start+n≤105)
    (j : Fin n) : Fin 105 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560001_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560001.support (supportIndex_relativeHlawka320Band1BoxCap560001 0 (by decide) j)).witness).Valid supportGridRelative2081d640n64 (2081/1441:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560001_through105 : ∀ j : Fin 41, ((model_relativeHlawka320Band1BoxCap560001.support (supportIndex_relativeHlawka320Band1BoxCap560001 64 (by decide) j)).witness).Valid supportGridRelative2081d640n64 (2081/1441:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560001 : ∀ j, ((model_relativeHlawka320Band1BoxCap560001.support j).witness).Valid supportGridRelative2081d640n64 (2081/1441:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560001 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560001_through64 a
    rwa [hEq] at hValid
  by_cases ht105 : j.val<105
  · let a : Fin 41 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560001 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560001_through105 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560001_0_valid : leaf_relativeHlawka320Band1BoxCap560001_0.Valid model_relativeHlawka320Band1BoxCap560001 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560001_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_1_valid : leaf_relativeHlawka320Band1BoxCap560001_1.Valid model_relativeHlawka320Band1BoxCap560001 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560001_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_2_valid : leaf_relativeHlawka320Band1BoxCap560001_2.Valid model_relativeHlawka320Band1BoxCap560001 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560001_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_3_valid : leaf_relativeHlawka320Band1BoxCap560001_3.Valid model_relativeHlawka320Band1BoxCap560001 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560001_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_4_valid : leaf_relativeHlawka320Band1BoxCap560001_4.Valid model_relativeHlawka320Band1BoxCap560001 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560001_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_5_valid : leaf_relativeHlawka320Band1BoxCap560001_5.Valid model_relativeHlawka320Band1BoxCap560001 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560001_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_6_valid : leaf_relativeHlawka320Band1BoxCap560001_6.Valid model_relativeHlawka320Band1BoxCap560001 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560001_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_7_valid : leaf_relativeHlawka320Band1BoxCap560001_7.Valid model_relativeHlawka320Band1BoxCap560001 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560001_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_8_valid : leaf_relativeHlawka320Band1BoxCap560001_8.Valid model_relativeHlawka320Band1BoxCap560001 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560001_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_9_valid : leaf_relativeHlawka320Band1BoxCap560001_9.Valid model_relativeHlawka320Band1BoxCap560001 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560001_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_10_valid : leaf_relativeHlawka320Band1BoxCap560001_10.Valid model_relativeHlawka320Band1BoxCap560001 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560001_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_11_valid : leaf_relativeHlawka320Band1BoxCap560001_11.Valid model_relativeHlawka320Band1BoxCap560001 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560001_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_12_valid : leaf_relativeHlawka320Band1BoxCap560001_12.Valid model_relativeHlawka320Band1BoxCap560001 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560001_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_13_valid : leaf_relativeHlawka320Band1BoxCap560001_13.Valid model_relativeHlawka320Band1BoxCap560001 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560001_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560001_14_valid : leaf_relativeHlawka320Band1BoxCap560001_14.Valid model_relativeHlawka320Band1BoxCap560001 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560001) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560001_14 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560001 : tree_relativeHlawka320Band1BoxCap560001.Valid model_relativeHlawka320Band1BoxCap560001 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560001_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560001_1_valid,⟨leaf_relativeHlawka320Band1BoxCap560001_2_valid,leaf_relativeHlawka320Band1BoxCap560001_3_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560001_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560001_5_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560001_6_valid,leaf_relativeHlawka320Band1BoxCap560001_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560001_8_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560001_9_valid,leaf_relativeHlawka320Band1BoxCap560001_10_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560001_11_valid,leaf_relativeHlawka320Band1BoxCap560001_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560001_13_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560001_14_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560001 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(2081/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560001.orders model_relativeHlawka320Band1BoxCap560001.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560001,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560001.orders model_relativeHlawka320Band1BoxCap560001.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560001.orders model_relativeHlawka320Band1BoxCap560001.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560001.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560000_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_9_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560001.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560001.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560001,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560001.signs i (model_relativeHlawka320Band1BoxCap560001.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560001 p (13/4 : ℝ) (2081/640:ℚ) (2081/1441:ℚ) supportGridRelative2081d640n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2081d640n64,support_relativeHlawka320Band1BoxCap560001,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560001 valid_relativeHlawka320Band1BoxCap560001
private def cap_relativeHlawka320Band1BoxCap560002_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1250000000393/1250000000000:ℚ),(35719/12500000:ℚ),(30047/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560002_0_valid : cap_relativeHlawka320Band1BoxCap560002_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560002_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560002_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(999717926783/1000000000000:ℚ),(8929/3125000:ℚ),(511411/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560002_2_valid : cap_relativeHlawka320Band1BoxCap560002_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560002_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560002 : ChartReplay 64 75 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2081d640n64 (by decide) (2081/1441:ℚ) 2466707875563674227704018785841847240319555876560561297942359508041104583084398761483439732090693758841446807727220358577534916031852538492508914465356842499832112501085603048835680480815322256045148398407050429670631433599075595206032305003856970250273659788011037831208183606532452559878296045619650848883964003945781591228121137898975256028164776223438387127203335181714245295864055283376386751478333525196063373552542848818011222091233734939440490955497639299634939915741904952142304669878569973166006487746219985988803692074177777327440967122346728365426535835744501847897601820517543900852504577394079923132230947169472050067218959610715236946916547820237285608541513866977504708058162900274189450901537847448185264350604572866124093670026247248555312418212563272568327569541673226851620293218765041523105426215409376851573939757899547854877454609474359403628102567958989736873227791040990408264566293416740992642919591507875654534377111462904516030940793959809620497369721079020971582243688639784711298641999569336520712912088465622658189442719224207104233932592519036718380079125606966592025280805856192650418087149464609967486334003305110209881516292016990934080982890802881056533991345272372632920849802021213959243066467106256782881281208656956266204102718201778312864931525712056119564192751484536346914917176231927372797247340710186929145713148920752251682458806569225560941597886134876612525937914536747323086372728073555035669821647698918031436882169692710470316172857568521333053845430514270079703958022472050750120614431986403864350817172513801212704372554820717970909634951690752206632641167015364161485924413464495363231091350615665534505100217276384144966302704384390187981516323710858202580081603142970667325431716621909829600049942191659303336556412074554067829169145666682938163029122504887979631965283560419632439651631405943351328965166612889985413921729300736741168625319440669994671327052027883258898788042529296399 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560002_0,cap_relativeHlawka320Band1BoxCap560000_1,cap_relativeHlawka320Band1BoxCap560002_2,cap_relativeHlawka320Band1BoxCap560000_0,cap_relativeHlawka320Band1BoxCap560000_2,cap_relativeHlawka320Band1BoxCap560000_3,cap_relativeHlawka320Band1BoxCap560000_5,cap_relativeHlawka320Band1BoxCap560000_4,cap_relativeHlawka320Band1BoxCap560000_6,cap_relativeHlawka320Band1BoxCap560000_8,cap_relativeHlawka320Band1BoxCap560000_7,cap_relativeHlawka320Band1BoxCap560000_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560002_0 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3547400166718225415443864467909266023156667170162575363038444632593445833790856048481167676516607111778550462500545245126778934075583737901056624498931210614433451688890729818976102763823722021303202217200974055384195737043333288450360383801143427 (-1021444775669451441/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560002_1 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3547247974498181130907367507307229527452586476033087346789697295039269393934013873834211562831845324986767396249980245220292238727611275446912202985102981759110544774841365450503631876154830964251428577570908183580636628031268585415474122798104834 (-20428019022426987/5000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560002_2 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3547516257891379033676276888840706335878819982462409768375940726923699925417627351592462914443783701784520327696235413299644802977651627152018656855392961173366820085527356876004394787499847716727764425113519293271726495704181770081156284264186114 (-510739104893968473/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560002_3 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3541490013800732579939914639966405901245812663654185304666659941082604976807582671577348546145477107478402579044269107516299889300914076362277759488170396302938639478829045310313161821195018100479365064126165265016142538903357453456478504438956289 (-509871498168269367/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560002_4 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3547512897837230946300392179683070488262524770856543602926968392274108763732040542597129114870198811045781104670330006683151316999033176396058232687196911890689136544232516547884727966708805007822817710654663102058608748496118347497991761251500289 (-1021477233111114591/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560002_5 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3546347453939634589737389466679140707671679992403198867428039986195286716674955976429305921660959209623430067618370504381712257772562162605332400744947890654133801342078861866093105282565711872181921043502144434608742007081266588449899370787688576 (-1021141646265687/250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560002_6 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3544530836757576715577607546982905781949555389964313102290180788004262493010810035671645379438087379286068074817473588718614244344510583228890295188209058602273867707450196500995578280239216310631927802933468914086086565235266596711061240373842048 (-40824742779842973/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560002_7 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3547145297494687254379590265096578291531553747830023564301675874075940011823320596299666375296506278985379805869618103919598719382374720869589873804671830247547091171570338605255303634265416052392447944668002674223177890602066469324417451964989704 (-510685690899783513/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560002_8 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3545645150528877734980539004233410340229516513806020770617155119059433447626406143421375193391217795703743838126255515275814742324630936784685486405908345424429295413461909675404408119233731332946132468901246353139514765567672809096225035219337480 (-2041878861354471921/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560002_9 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3546291609318758857330292435812085348613923406335515600149437609689503854658871019379469030714866436069165777266714157172206046784165392905752337589333381209548956353589409309900340633991690164480732272453359827793176756624106323420280783114223746 (-326760183200553/80000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560002_10 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3544805631883619592826866273991043703498134081982899835841995861560082956762919501568060327513789338340438863863420515724073256168112613172317339914728758252327404837532764845701424946245502248964950222272604563728434122711992782944667138590654594 (-1020697702011913971/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560002_11 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3543375420928560649991089955760587751622556497356503675691243375760902533256738320607730069361692454968700417775955389246576542523753138337700442897395735675153753098384975765900547750534535274354094210271125683623008714555473687101748199694049410 (-2040571743637024629/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560002_12 : ReplayLeaf 75 12 := (decodeReplayLeaf 16 3543335100278787161040778532109401804727656738859181823639256667143309455461764610999404540068001557971416072643396414547982834082626103078253748238910661756985608350817297323477955490335687851289823025988892435607684290582482436824358293674750082 (-2040548546562830523/500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560002 : ChartTree 75 12 :=
  .split 0 true
    (.split 1 true
      (.split 2 false
        (.split 0 false
          (.split 1 false
            (.split 2 true
              (.split 0 true
                (.leaf leaf_relativeHlawka320Band1BoxCap560002_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560002_1)
                  (.leaf leaf_relativeHlawka320Band1BoxCap560002_2)))
              (.leaf leaf_relativeHlawka320Band1BoxCap560002_3))
            (.leaf leaf_relativeHlawka320Band1BoxCap560002_4))
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560002_5)
            (.leaf leaf_relativeHlawka320Band1BoxCap560002_6)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560002_7))
      (.leaf leaf_relativeHlawka320Band1BoxCap560002_8))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560002_9)
          (.leaf leaf_relativeHlawka320Band1BoxCap560002_10))
        (.leaf leaf_relativeHlawka320Band1BoxCap560002_11))
      (.leaf leaf_relativeHlawka320Band1BoxCap560002_12))

private def supportIndex_relativeHlawka320Band1BoxCap560002 {n : ℕ} (start : ℕ) (h : start+n≤75)
    (j : Fin n) : Fin 75 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560002_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560002.support (supportIndex_relativeHlawka320Band1BoxCap560002 0 (by decide) j)).witness).Valid supportGridRelative2081d640n64 (2081/1441:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560002_through75 : ∀ j : Fin 11, ((model_relativeHlawka320Band1BoxCap560002.support (supportIndex_relativeHlawka320Band1BoxCap560002 64 (by decide) j)).witness).Valid supportGridRelative2081d640n64 (2081/1441:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560002 : ∀ j, ((model_relativeHlawka320Band1BoxCap560002.support j).witness).Valid supportGridRelative2081d640n64 (2081/1441:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560002 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560002_through64 a
    rwa [hEq] at hValid
  by_cases ht75 : j.val<75
  · let a : Fin 11 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560002 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560002_through75 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560002_0_valid : leaf_relativeHlawka320Band1BoxCap560002_0.Valid model_relativeHlawka320Band1BoxCap560002 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560002_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560002_1_valid : leaf_relativeHlawka320Band1BoxCap560002_1.Valid model_relativeHlawka320Band1BoxCap560002 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560002_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560002_2_valid : leaf_relativeHlawka320Band1BoxCap560002_2.Valid model_relativeHlawka320Band1BoxCap560002 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560002_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560002_3_valid : leaf_relativeHlawka320Band1BoxCap560002_3.Valid model_relativeHlawka320Band1BoxCap560002 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560002_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560002_4_valid : leaf_relativeHlawka320Band1BoxCap560002_4.Valid model_relativeHlawka320Band1BoxCap560002 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560002_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560002_5_valid : leaf_relativeHlawka320Band1BoxCap560002_5.Valid model_relativeHlawka320Band1BoxCap560002 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560002_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560002_6_valid : leaf_relativeHlawka320Band1BoxCap560002_6.Valid model_relativeHlawka320Band1BoxCap560002 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560002_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560002_7_valid : leaf_relativeHlawka320Band1BoxCap560002_7.Valid model_relativeHlawka320Band1BoxCap560002 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560002_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560002_8_valid : leaf_relativeHlawka320Band1BoxCap560002_8.Valid model_relativeHlawka320Band1BoxCap560002 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560002_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560002_9_valid : leaf_relativeHlawka320Band1BoxCap560002_9.Valid model_relativeHlawka320Band1BoxCap560002 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560002_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560002_10_valid : leaf_relativeHlawka320Band1BoxCap560002_10.Valid model_relativeHlawka320Band1BoxCap560002 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560002_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560002_11_valid : leaf_relativeHlawka320Band1BoxCap560002_11.Valid model_relativeHlawka320Band1BoxCap560002 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560002_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560002_12_valid : leaf_relativeHlawka320Band1BoxCap560002_12.Valid model_relativeHlawka320Band1BoxCap560002 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560002) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560002_12 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560002 : tree_relativeHlawka320Band1BoxCap560002.Valid model_relativeHlawka320Band1BoxCap560002 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560002_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560002_1_valid,leaf_relativeHlawka320Band1BoxCap560002_2_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560002_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560002_4_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560002_5_valid,leaf_relativeHlawka320Band1BoxCap560002_6_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560002_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560002_8_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560002_9_valid,leaf_relativeHlawka320Band1BoxCap560002_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560002_11_valid⟩,leaf_relativeHlawka320Band1BoxCap560002_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560002 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(2081/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560002.orders model_relativeHlawka320Band1BoxCap560002.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560002,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560002.orders model_relativeHlawka320Band1BoxCap560002.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560002.orders model_relativeHlawka320Band1BoxCap560002.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560002.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560002_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560002_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_9_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560002.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560002.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560002,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560002.signs i (model_relativeHlawka320Band1BoxCap560002.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560002 p (13/4 : ℝ) (2081/640:ℚ) (2081/1441:ℚ) supportGridRelative2081d640n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2081d640n64,support_relativeHlawka320Band1BoxCap560002,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560002 valid_relativeHlawka320Band1BoxCap560002
private def cap_relativeHlawka320Band1BoxCap560003_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997179266343/10000000000000:ℚ),(511411/100000000:ℚ),(60089/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560003_3_valid : cap_relativeHlawka320Band1BoxCap560003_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560003_3) (p:=(13/4:ℚ)) (caps:=![⟨(610351563/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560003_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9994359038449/10000000000000:ℚ),(63921/12500000:ℚ),(63921/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560003_4_valid : cap_relativeHlawka320Band1BoxCap560003_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560003_4) (p:=(13/4:ℚ)) (caps:=![⟨(610351563/5000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(610351563/5000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(610351563/5000000000000:ℚ)⟩,⟨(11613350733/10000000000000:ℚ),(11613350733/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560003 : ChartReplay 64 137 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2081d640n64 (by decide) (2081/1441:ℚ) 2925258616307838699229483451933675759090558880079127418258440486962069532234547654489642198160400560771256452468715685909479957614222492297995645172795404833199337677373838746053351944282497578278559375221833144089801848464942351483379377623330210609932616069356157722082708550747641033111283370795914534210176804508084553742393298085875514123292907516807002260423996634454797643391562138284179303095585936357213994098301802524648835235331995123091413888009631047655789081152829912518483974481338920469439399546043180962961824018395351335783174162701445090352935151893402256568421263370313744429331450497692688066737301824920614844548785008349955730646964005525728447113112323966033788701990493334697409981966553062468269316523616568194037122042550463499054313821327167044182668551073475488985733422077403375574219304155382058739996522849866239851891470632559885738005185057806534228671397009910363130382843245000543384033639706794413453393109560280570070495720953040691411390791846647206793169169799500611880598349381925155570923503180300203450102906970356723471174401783206051184325623094797600840664897724520230447345944080759180771785820531815905526813438344070016731647813081222782138036025229844420315204321995073937106423050066943776720776497181922805357469754518622160839800948818011162006451361685709710691776623093229328671963091953374813747179505776140422544121602100915059255966009763546245399639540652968326783267617721069467418845395108482626652015383032226378998963641160815765570241100828825984556012804224095082025106620208920275046149953595065204042449421374336131926544903544666691864937106423091651191922614672693570591429212852355625860885668959851094157791658372674118904407740017842152167907768268966282359096648710298180016960259769587400111629841842397695233072478143638531141600860116462030227804277066892362586651348749894218732014476314989081056301937138592965438868696380173697244384265559020974918090335925563936848042942154548703284997162648988044712718602606865124219027896854651585919506446895286880226824238128159796044364248599821156629289394106984536960236535201664172694468339662198018509662861253172298092140446696574277726122228245967583376869928538642636067129799796203942189686955006599182994342349957764319203294570806622660860086918648209493971316450292651787524050558714735396240849211904284584292973682852720210751363081198400434665571913319082183290780963775684202094877241500718454691464504699215208151866300589453100701605377905452374792704928640305252249298010478320607276484345324154959280791746850497582405871190619499812277806250037998042491174397684520583550811629518091633367516444747775134207973185661065172865852254334616078318387206083066746970508609166266667890349363003118415543359973863182338187549148315997638529822746115700640188991947855004341473155082957011639031168874493497914912368519423260682133674443412586047820187386385260541638447433279154960227217810003363227554626758008967437350855175045170432206467055938783022837702328885601149727087116655519521856839891127691167628762026618487173822011519378446831681385570380538825556527962201135399075609122390381740773488996547287039752711210410246341876999086390775438435960832981919562949973967731244989359930944747999945855949192209686626063848750259807244358994312596742088872648452142244393127204031201808918367846930933952915813770800266505241687791935671408692649212587537371253805501075881762996918480486773055374392286611439276028336211399352682891414712846588736994241219863468853729648852472256908912731489789737166426127 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560000_1,cap_relativeHlawka320Band1BoxCap560000_0,cap_relativeHlawka320Band1BoxCap560000_2,cap_relativeHlawka320Band1BoxCap560003_3,cap_relativeHlawka320Band1BoxCap560003_4,cap_relativeHlawka320Band1BoxCap560000_5,cap_relativeHlawka320Band1BoxCap560000_6,cap_relativeHlawka320Band1BoxCap560000_7,cap_relativeHlawka320Band1BoxCap560000_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560003_0 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547486512295744547808440979629888748060247463085951953402926435243391659618886328962728714332143892795710822952837619786107304183290300822420114577211886851596851173542328829445254788986428433844756399585918322001093697164933223841798726871122176 (-255367408358352483/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_1 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547358752097333899298242002373427915326919056233364907548582499071657578462532773685495368304173472360061731902850115103694543701386209694171361189465594474422066040607014027514856643634552835130821945278292605446108951687527017833459678116544768 (-1021432837113673827/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_2 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547413085996188895426477374925466972608546324903878204500316268507642840493305752280344740095120116763140514161422295511299779527309431497794407334986575792557542311858509699444924486776921526668418803183214133994676168185192594159866084406943873 (-1021448511124643919/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_3 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547501906032189143846120330163230834444289764349266557318400998583867637992403810112395313367256507581371122542046508536733408517662733387457041767321404346372122088330651236990720630865855962175729246285150408414735557905922707300061574385320067 (-2042948110857678969/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_4 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547481146627880631656350325085288544776486421627660362151242803185625694390100175448051748814216213833840801767067483534076632087445688193751409512973755139793600758260725203803557815485452290243899387943210244304949623475818457452023351511056644 (-2042936171717729343/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_5 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547488023017765033316783333894529580196781053373693885177095120280145240948608195339858888548549181056082698290390980438522027094886670155096705995059293650821256620590153820124004665085691463382650651575632240299249403235443688519010910084497668 (-2042940156164439753/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_6 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547390086555781710604303440033878293148893890254145237616229534522573514099423542023261616636308491064773541242665683774676479158027755761433111711597238967994594647972649805237373738835174396497438435412647028455175096551258160659846929752228096 (-1021441867062623409/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_7 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547376125400563408761491494620610965992475435943401792854860042776343986991647923247079800189257824206406611671019604554795350147122913806138792595459807112573151847736624011423596022298915980601216452202158768202633648207882854134661563594014976 (-510718927330517883/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_8 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547009436700617051795131035278328243618591530597420503353519432278489386786613313701551683179689158319894059831825262397410077205841209144823233109954339432559038023680383721692143980849145817190521313917290966819759666663553010425582729799368960 (-255333067589527647/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_9 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3546316900889127552206063118605805754376889125800455544690148316763696905174021316646176897671366126272637461250409824517270575145153851800404470917199322850952432127928856603965968908094488044130388389701032976926304508088244147533402083189112960 (-2042265672022618197/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_10 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3545542447478452498265549398389921995314355908915723880641996462932630560071866651379643244342414442023314627494561758705394451154275634075077021390952489413788570097027018864663594958302960519116713969736502866109274549503471666487537708083277952 (-1020909854226027759/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_11 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547136415491087529906121596234809805712474662437399173629904842348044978037185147402279920328649170362297108748504556427254079634862456462874117624594215804846207395738249893971921619387996191238016108602814818527625182645343243479926649675997312 (-2042737686183182829/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_12 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547077757801622885479181371344268727930969187059424138883196965328718753648441772308183801837372951659835817711095234727328575701919054428160009033824519647560128254775567233284295863747004187604799539341761253424514912182344511140140924294525058 (-2042703903654764499/500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_13 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3546468546123612630621166534925927392340506416223631472674156788390308166778322827927594590373736609105053826892194966215495678772836974836959945684841485522840790619717446864698689147573207470633855720774153213394883863284895762099891071714119810 (-204235301594577261/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_14 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547539309425649303302852948068797570535797519213974770106359304568136639519494900281481560268503542511304271003448504968488264861638212929996987722308928543617914794310878744471351630026590584962224402025833504007578660099510869146078168595267846 (-102148485698054907/25000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_15 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3543323587535117744043361874153737983968595523299194464435527012281075123158208074724264061615172060021473040324722145168566686861149196165417908910970553773923405103867137512428820235171684039748803051122313816437278572404175500519987444418601090 (-1020270970099929399/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560003_16 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3547390373072026825457660682960849921475920682315095052373322544904985427575544126722885771459290664691398589611623258005954717030367514006640014716266103840273711107347969566387866136084998138507019287660204762113277999611576641559802119215874312 (-2042883880350593769/500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560003 : ChartTree 137 9 :=
  .split 2 true
    (.split 1 true
      (.split 0 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560003_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560003_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka320Band1BoxCap560003_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band1BoxCap560003_3)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band1BoxCap560003_4)
                        (.leaf leaf_relativeHlawka320Band1BoxCap560003_5))))))
              (.leaf leaf_relativeHlawka320Band1BoxCap560003_6))
            (.split 1 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560003_7)
              (.leaf leaf_relativeHlawka320Band1BoxCap560003_8)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560003_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560003_10))
            (.leaf leaf_relativeHlawka320Band1BoxCap560003_11)))
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560003_12)
          (.leaf leaf_relativeHlawka320Band1BoxCap560003_13)))
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560003_14)
        (.leaf leaf_relativeHlawka320Band1BoxCap560003_15)))
    (.leaf leaf_relativeHlawka320Band1BoxCap560003_16)

private def supportIndex_relativeHlawka320Band1BoxCap560003 {n : ℕ} (start : ℕ) (h : start+n≤137)
    (j : Fin n) : Fin 137 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560003_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560003.support (supportIndex_relativeHlawka320Band1BoxCap560003 0 (by decide) j)).witness).Valid supportGridRelative2081d640n64 (2081/1441:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560003_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560003.support (supportIndex_relativeHlawka320Band1BoxCap560003 64 (by decide) j)).witness).Valid supportGridRelative2081d640n64 (2081/1441:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560003_through137 : ∀ j : Fin 9, ((model_relativeHlawka320Band1BoxCap560003.support (supportIndex_relativeHlawka320Band1BoxCap560003 128 (by decide) j)).witness).Valid supportGridRelative2081d640n64 (2081/1441:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560003 : ∀ j, ((model_relativeHlawka320Band1BoxCap560003.support j).witness).Valid supportGridRelative2081d640n64 (2081/1441:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560003 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560003_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560003 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560003_through128 a
    rwa [hEq] at hValid
  by_cases ht137 : j.val<137
  · let a : Fin 9 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560003 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560003_through137 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560003_0_valid : leaf_relativeHlawka320Band1BoxCap560003_0.Valid model_relativeHlawka320Band1BoxCap560003 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560003_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_1_valid : leaf_relativeHlawka320Band1BoxCap560003_1.Valid model_relativeHlawka320Band1BoxCap560003 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560003_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_2_valid : leaf_relativeHlawka320Band1BoxCap560003_2.Valid model_relativeHlawka320Band1BoxCap560003 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560003_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_3_valid : leaf_relativeHlawka320Band1BoxCap560003_3.Valid model_relativeHlawka320Band1BoxCap560003 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560003_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_4_valid : leaf_relativeHlawka320Band1BoxCap560003_4.Valid model_relativeHlawka320Band1BoxCap560003 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560003_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_5_valid : leaf_relativeHlawka320Band1BoxCap560003_5.Valid model_relativeHlawka320Band1BoxCap560003 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560003_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_6_valid : leaf_relativeHlawka320Band1BoxCap560003_6.Valid model_relativeHlawka320Band1BoxCap560003 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560003_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_7_valid : leaf_relativeHlawka320Band1BoxCap560003_7.Valid model_relativeHlawka320Band1BoxCap560003 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560003_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_8_valid : leaf_relativeHlawka320Band1BoxCap560003_8.Valid model_relativeHlawka320Band1BoxCap560003 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560003_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_9_valid : leaf_relativeHlawka320Band1BoxCap560003_9.Valid model_relativeHlawka320Band1BoxCap560003 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560003_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_10_valid : leaf_relativeHlawka320Band1BoxCap560003_10.Valid model_relativeHlawka320Band1BoxCap560003 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560003_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_11_valid : leaf_relativeHlawka320Band1BoxCap560003_11.Valid model_relativeHlawka320Band1BoxCap560003 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560003_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_12_valid : leaf_relativeHlawka320Band1BoxCap560003_12.Valid model_relativeHlawka320Band1BoxCap560003 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560003_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_13_valid : leaf_relativeHlawka320Band1BoxCap560003_13.Valid model_relativeHlawka320Band1BoxCap560003 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560003_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_14_valid : leaf_relativeHlawka320Band1BoxCap560003_14.Valid model_relativeHlawka320Band1BoxCap560003 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560003_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_15_valid : leaf_relativeHlawka320Band1BoxCap560003_15.Valid model_relativeHlawka320Band1BoxCap560003 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560003_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560003_16_valid : leaf_relativeHlawka320Band1BoxCap560003_16.Valid model_relativeHlawka320Band1BoxCap560003 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560003) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560003_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560003 : tree_relativeHlawka320Band1BoxCap560003.Valid model_relativeHlawka320Band1BoxCap560003 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560003_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560003_1_valid,⟨leaf_relativeHlawka320Band1BoxCap560003_2_valid,⟨leaf_relativeHlawka320Band1BoxCap560003_3_valid,⟨leaf_relativeHlawka320Band1BoxCap560003_4_valid,leaf_relativeHlawka320Band1BoxCap560003_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560003_6_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560003_7_valid,leaf_relativeHlawka320Band1BoxCap560003_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560003_9_valid,leaf_relativeHlawka320Band1BoxCap560003_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560003_11_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560003_12_valid,leaf_relativeHlawka320Band1BoxCap560003_13_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560003_14_valid,leaf_relativeHlawka320Band1BoxCap560003_15_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560003_16_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560003 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(2081/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560003.orders model_relativeHlawka320Band1BoxCap560003.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560003,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560003.orders model_relativeHlawka320Band1BoxCap560003.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560003.orders model_relativeHlawka320Band1BoxCap560003.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560003.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560000_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560003_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560003_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560000_9_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560003.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560003.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560003,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560003.signs i (model_relativeHlawka320Band1BoxCap560003.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560003 p (13/4 : ℝ) (2081/640:ℚ) (2081/1441:ℚ) supportGridRelative2081d640n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2081d640n64,support_relativeHlawka320Band1BoxCap560003,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560003 valid_relativeHlawka320Band1BoxCap560003
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(2081/640 : ℝ)) (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 4 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560000 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560001 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560002 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560003 p ha hb X h he ht

#print axioms solution
