-- Prove2me | solution 1 for Hlawka330.b3r72
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:41:41.991408+00:00
-- url     : https://prove2.me/submissions/9cd60b56-2612-449c-b64a-1367f46832b4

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

def gridExponentsRelative2233d640n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219709969925, 10219709969928), (10440782191034, 10440782191037), (10663204276888, 10663204276891),
  (10886964137442, 10886964137445), (11112049967684, 11112049967687), (11338450236872, 11338450236875), (11566153678317, 11566153678320),
  (11795149279698, 11795149279701), (12025426273851, 12025426273854), (12256974130018, 12256974130021), (12489782545526, 12489782545529),
  (12723841437861, 12723841437864), (12959140937118, 12959140937121), (13195671378815, 13195671378818), (13433423297020, 13433423297023),
  (13672387417816, 13672387417819), (13912554653039, 13912554653042), (14153916094307, 14153916094310), (14396463007311, 14396463007314),
  (14640186826349, 14640186826352), (14885079149100, 14885079149103), (15131131731615, 15131131731618), (15378336483523, 15378336483526),
  (15626685463431, 15626685463434), (15876170874519, 15876170874522), (16126785060303, 16126785060306), (16378520500581, 16378520500584),
  (16631369807527, 16631369807530), (16885325721949, 16885325721952), (17140381109683, 17140381109686), (17396528958132, 17396528958135),
  (17653762372933, 17653762372936), (17912074574749, 17912074574752), (18171458896185, 18171458896188), (18431908778809, 18431908778812),
  (18693417770289, 18693417770292), (18955979521628, 18955979521631), (19219587784507, 19219587784510), (19484236408704, 19484236408707),
  (19749919339627, 19749919339630), (20016630615908, 20016630615911), (20284364367102, 20284364367105), (20553114811447, 20553114811450),
  (20822876253709, 20822876253712), (21093643083096, 21093643083099), (21365409771242, 21365409771245), (21638170870255, 21638170870258),
  (21911921010831, 21911921010834), (22186654900426, 22186654900429), (22462367321489, 22462367321492), (22739053129752, 22739053129755),
  (23016707252564, 23016707252567), (23295324687293, 23295324687296), (23574900499762, 23574900499765), (23855429822741, 23855429822744),
  (24136907854483, 24136907854486), (24419329857305, 24419329857308), (24702691156207, 24702691156210), (24986987137535, 24986987137538),
  (25272213247688, 25272213247691), (25558364991851, 25558364991854), (25845437932774, 25845437932777), (26133427689584, 26133427689587),
  (26422329936628, 26422329936631)
]

def supportGridRelative2233d640n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative2233d640n64[i.val]!⟩

theorem supportGridValidRelative2233d640n64 : supportGridRelative2233d640n64.Valid (2233/1593:ℚ) (2233/1593:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (279/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (109939625789/500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (7519981089/50000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (609939625789/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(609939625789/500000000000:ℚ)) (y:=(2:ℚ)) (p:=(279/80:ℚ)) ⟨609939625789, 500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (685139436679/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(685139436679/500000000000:ℚ)) (y:=(3:ℚ)) (p:=(279/80:ℚ)) ⟨685139436679, 500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (279/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(813619067/641700000:ℚ),(374360241/178250000:ℚ),(727283/1000000:ℚ),(109939625789/500000000000:ℚ),(7519981089/50000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0720_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000771/2000000000000:ℚ),(40633/25000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0720_0_valid : cap_relativeHlawka330Band3Box0720_0.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0720_0) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0720_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000771/2000000000000:ℚ),(28989/100000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0720_1_valid : cap_relativeHlawka330Band3Box0720_1.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0720_1) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(157968891/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(157968891/2500000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0720_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499582675969/2500000000000:ℚ),(74019/25000000:ℚ),(6501/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0720_2_valid : cap_relativeHlawka330Band3Box0720_2.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0720_2) (p:=(279/80:ℚ)) (caps:=![⟨(157968891/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(157968891/2500000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0720_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(827881/50000000:ℚ),(3249/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0720_3_valid : cap_relativeHlawka330Band3Box0720_3.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0720_3) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0720_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(3249/2000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0720_4_valid : cap_relativeHlawka330Band3Box0720_4.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0720_4) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0720_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0720_5_valid : cap_relativeHlawka330Band3Box0720_5.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0720_5) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0720_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2490672264863/2500000000000:ℚ),(1654929/100000000:ℚ),(1654929/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0720_6_valid : cap_relativeHlawka330Band3Box0720_6.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0720_6) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0720_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(827881/50000000:ℚ),(90869/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0720_7_valid : cap_relativeHlawka330Band3Box0720_7.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0720_7) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0720_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(90869/10000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0720_8_valid : cap_relativeHlawka330Band3Box0720_8.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0720_8) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0720_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0720_9_valid : cap_relativeHlawka330Band3Box0720_9.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0720_9) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0720 : ChartReplay 64 136 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2233d640n64 (by decide) (2233/1593:ℚ) 38442809379550598063680729104664179345851463193833019336182298131327428170183327423791121969739024357037341698293360396741403139516895919344321349391058518760139915913739859338952590426260215860145388035302325773522921904617696457756828811390025868215127680087310243526017735714005227706908628520566309618821801778254289544060410299641172824654965665735397079615642337430657770014735098624998534359801936396853003465829498278822138022621170638473635457789630586236111315807488507964715017586195558003764398058134949652643259360786626232897176883143962031630283281832774115269989858818607378099801578909005858525933832011336415007055635324621019718779506361851080800871431706849995099721897792664321963927677183252323590252260322337854891454925354685330334821100314075248475241162497452246828457573530228635810650990923008885866887572632281647686492219196415977773736286807352743168833662918445465555274449417450762033765792788143103562087632941641736971346578504710048179061519771348619395363113855296495356340565628213769271129036535388120217258615882624063665008644773279943979429943605318897087517143759498742341686979666943004482456561595613918090715387934327704533530748141129956792725931992043042474882640625183186446494260370308987031729041866454487644366102972292801278558945676569809887516705336378896718414917739912827460951898586896751034749400418640865389055539965415095029601170323531262918072713555352012539492947275432922158648952890385282737237867443915970451431446101647611177322512440312098042687174472500914570442665155705617181978587531541350161419880763751838655404678845623503576196810972728306948629435228974341884228673738758932389551355890666317720827265968750261895899603060123019125553151332285754779170759919815243868620160449050213147364279945918563721932413456592340651294062672484986884467907674518166712003350291703725633004597692251864334747068525107437023772269905227219341547592047524980082144325595095882310628327267218386471677280718112398968349977457757519497847269467043562017745143144159138667698133032368099109542759881758990659531550587993960629458264040384090548286186976310470514233141999614489603075894313019079538414610714800070247013305678658949283906984350699769683116261427888719471184134395286622101689134690370188703345669952201256547329514531570605977141593410135578377169355333205434336385214366922051157277155910774433578418230185838033824330379760190040120866859862236519638963893757165577836230057512430904982841608032025308476369227933099299959714252096413192354529812071815192739697322329327001798927898143804738979458827397785770158005599313628377261366461761471997048814237141890803764219856730806798881014908651359625971914404380631528611315088727157959027042696011082549891249017362581801698553404265656941832029401687393876733710842963510444582951030343483215797794236185474456695066378886634189399608123295620254344717995675498960539706759884736556024532147071975047421948347263057631776646340151458011599905238629662014717577707956621232144038429420383700389571260746174194695168020533662781741226788536962498243738350696983598299485394472113328196535598091309130668997401400287986934951463801701082343196141687878079212344133057621669557309471479464456181942672767515778322105961870304592423663466094040824377555760591106777211334309920735925365204470227267437876353955356874219799975305334397673005643135040380355621878034067042242763692701375346766728413970142254652540953733133099758001265108035421320265329501085892133259658937202707309797993955621391 j.val
  caps := ![cap_relativeHlawka330Band3Box0720_0,cap_relativeHlawka330Band3Box0720_1,cap_relativeHlawka330Band3Box0720_2,cap_relativeHlawka330Band3Box0720_3,cap_relativeHlawka330Band3Box0720_4,cap_relativeHlawka330Band3Box0720_5,cap_relativeHlawka330Band3Box0720_6,cap_relativeHlawka330Band3Box0720_7,cap_relativeHlawka330Band3Box0720_8,cap_relativeHlawka330Band3Box0720_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0720_0 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3998326856730892377571242065269841561815984633597362997005234929832874324378887602243190304620117464850551745984261547340071914579086692174555543515761491472990218125538883642539756455148366130567874835027960819031041686204342385155612190739357952 (-32834660331944983970889/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_1 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3998546145846167349089218961185135164120959700746453641204882900928859567899628417655665120181064221908408086073428614469499013472477292280795559270094509640333432090285908443951831895655406255309267667762070546194162090024956719813647784032166144 (-164182305336272291113639/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_2 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3999222714888722500769654643607724590324324895368499906522457109485615156913651279135496372280962673578409968123936702385669805557163845967274306659859867706776680664701503676950902377565536761257869549031193984272470909706893043469999789111246977 (-164210083334146515840613/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_3 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 4000324812649206940882489210540998519891978214712368870613207022946258800880307733239382362352147439215498259987867926144764304154887400778715914551139722232312457794620985610435962974941258955137173210555878889680262201677470638877671260923453698 (-41063834132908539364813/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_4 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 4000191764923725661500223774281976918482475782710775781658590194838927871134302837430714997454591252726918371419868375210825092765789777743819903430723354286879170801523410642086626260038130738320953045718775316135820219855605950297045781203476736 (-164249874339030194800169/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_5 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 4000185253190881068144793190515499496399982099612828650131888465472451024690858246989730268954153220996907764288121653435336952082499266917590605347163553514051135926123967470558819607490326206920703698145452565326624791801699070302614550957089024 (-41062401934165255053931/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_6 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 4000071193678375013707869925492037413575156720446993586058590272647733345854028692388084495909183415777752700924989467422194758151713000855205228257307889934310301612238883285389715094645195974993168570136602621308571677482535988620350830810325248 (-164244926270206164559783/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_7 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3999220969744320062646861143487552899808955904726846387311812048471041629192594152641697678416578568720593947809812311223378683956664783794248367246521644498387509586380959275878307401794545374245338840442069969821058421301201004075139643642847362 (-82105007986591706830193/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_8 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3999008765394380187067249498915869495329785936092639818802028369613407505068460316315837195206001153996221792932705017226305049811329280826774254767531242955396384280671732739259994515502727001480636647258988237515909826076859278089994188026908802 (-164201296789604274664747/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_9 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3999429032632171249966151181480056414697531145970712400843912034434058356358164958182210917876475868871494086998540749197973223502210777720820403617857244169845835055605840070590986664717322266410621868240261622440953835175643239166784477244309632 (-32843711074327566604889/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_10 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3998188391243685063259611953555330128707940947868966534970516045701370447792885888465989962348977487914771513561918517012265853222160751612845065244329992293093377213043597885045761053447198509697890342528314053299615886212425988645408754823585920 (-16416761601852388392389/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_11 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 4000326792215991718852750172229207933262374567128136187425216620208569238907345651370303178604445282603191091380381161251185273488251253392236350165503753585138049169110147779708534335896834956592684255277941440277231231960892766941259733182017664 (-41063854196876713325021/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_12 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 4000183898750449410015305653519022179036849308633169482212687012043821315707012514405756714757611014080499418391687520199846296925250146829725410634311250482498745369610524456799048989010506098740376935987856692218339963241922880341314831731064960 (-164249550143015462469529/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_13 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 4000149829364206556783446413572418930167744287122489899073953259134260593841950275849785429883960873541725192144292473357910357722647410408861512347229923420094872787494310194499573969035784753710209054656402863780530931765625167400490246407172224 (-164248150299710204670253/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_14 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3998966543318615468073271546688351248589775729274034067967945185874444697301318622330330084741313990654173301000298989073383485416638932870427582944663013519201255185160204542851684411715717974219077743702399369255853186048038217218039705535340800 (-16419956549875736474983/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_15 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3998960708805986517964231722399727100763912800000944219339171919089902403577017804082964314785767227079077426478752787869911324142322286985901248683617765128528282978296860675818706279236443498062585018970671562969449489479612139443894392690139395 (-41049831410877813661271/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_16 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3998108869962186746434881867361636181041655686060806844263396540070903847773459418137459025945015694408353456221829403634645403150689147808387254013226543593787576286176283759616027371876739131504080875593232597106959684147070740921762859301503106 (-32832870245993974331983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_17 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3999981514093639649170022860331968841379397827538912000018544223437410567663585493195584687966710748307715393417979316580141878556819198045165582269382689910518858469214843831848438746496418118131684011596896912326055544754229960431275069881278729 (-32848248124114942398983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0720_18 : ReplayLeaf 136 10 := (decodeReplayLeaf 16 3987671343620219730670613173255082634992666405693315905061468510133252319098897446780877789214817318575177243318240128152658009143259260676516741701460071544347134487231523341344028618906629107262362150708776011663185659954023180517936148273783049 (-16373578129093950141983/3565000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0720 : ChartTree 136 10 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0720_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0720_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band3Box0720_2)
                    (.leaf leaf_relativeHlawka330Band3Box0720_3))))
              (.leaf leaf_relativeHlawka330Band3Box0720_4))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0720_5)
              (.leaf leaf_relativeHlawka330Band3Box0720_6)))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0720_7)
            (.leaf leaf_relativeHlawka330Band3Box0720_8)))
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0720_9)
              (.leaf leaf_relativeHlawka330Band3Box0720_10))
            (.leaf leaf_relativeHlawka330Band3Box0720_11))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0720_12)
            (.leaf leaf_relativeHlawka330Band3Box0720_13))))
      (.split 0 true
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0720_14)
          (.leaf leaf_relativeHlawka330Band3Box0720_15))
        (.leaf leaf_relativeHlawka330Band3Box0720_16)))
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band3Box0720_17)
      (.leaf leaf_relativeHlawka330Band3Box0720_18))

private def supportIndex_relativeHlawka330Band3Box0720 {n : ℕ} (start : ℕ) (h : start+n≤136)
    (j : Fin n) : Fin 136 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0720_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0720.support (supportIndex_relativeHlawka330Band3Box0720 0 (by decide) j)).witness).Valid supportGridRelative2233d640n64 (2233/1593:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0720_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0720.support (supportIndex_relativeHlawka330Band3Box0720 64 (by decide) j)).witness).Valid supportGridRelative2233d640n64 (2233/1593:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0720_through136 : ∀ j : Fin 8, ((model_relativeHlawka330Band3Box0720.support (supportIndex_relativeHlawka330Band3Box0720 128 (by decide) j)).witness).Valid supportGridRelative2233d640n64 (2233/1593:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0720 : ∀ j, ((model_relativeHlawka330Band3Box0720.support j).witness).Valid supportGridRelative2233d640n64 (2233/1593:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0720 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0720_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0720 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0720_through128 a
    rwa [hEq] at hValid
  by_cases ht136 : j.val<136
  · let a : Fin 8 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0720 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0720_through136 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0720_0_valid : leaf_relativeHlawka330Band3Box0720_0.Valid model_relativeHlawka330Band3Box0720 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band3Box0720_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_1_valid : leaf_relativeHlawka330Band3Box0720_1.Valid model_relativeHlawka330Band3Box0720 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0720_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_2_valid : leaf_relativeHlawka330Band3Box0720_2.Valid model_relativeHlawka330Band3Box0720 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0720_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_3_valid : leaf_relativeHlawka330Band3Box0720_3.Valid model_relativeHlawka330Band3Box0720 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0720_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_4_valid : leaf_relativeHlawka330Band3Box0720_4.Valid model_relativeHlawka330Band3Box0720 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0720_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_5_valid : leaf_relativeHlawka330Band3Box0720_5.Valid model_relativeHlawka330Band3Box0720 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0720_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_6_valid : leaf_relativeHlawka330Band3Box0720_6.Valid model_relativeHlawka330Band3Box0720 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0720_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_7_valid : leaf_relativeHlawka330Band3Box0720_7.Valid model_relativeHlawka330Band3Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0720_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_8_valid : leaf_relativeHlawka330Band3Box0720_8.Valid model_relativeHlawka330Band3Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0720_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_9_valid : leaf_relativeHlawka330Band3Box0720_9.Valid model_relativeHlawka330Band3Box0720 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0720_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_10_valid : leaf_relativeHlawka330Band3Box0720_10.Valid model_relativeHlawka330Band3Box0720 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0720_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_11_valid : leaf_relativeHlawka330Band3Box0720_11.Valid model_relativeHlawka330Band3Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0720_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_12_valid : leaf_relativeHlawka330Band3Box0720_12.Valid model_relativeHlawka330Band3Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0720_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_13_valid : leaf_relativeHlawka330Band3Box0720_13.Valid model_relativeHlawka330Band3Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0720_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_14_valid : leaf_relativeHlawka330Band3Box0720_14.Valid model_relativeHlawka330Band3Box0720 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0720_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_15_valid : leaf_relativeHlawka330Band3Box0720_15.Valid model_relativeHlawka330Band3Box0720 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0720_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_16_valid : leaf_relativeHlawka330Band3Box0720_16.Valid model_relativeHlawka330Band3Box0720 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0720_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_17_valid : leaf_relativeHlawka330Band3Box0720_17.Valid model_relativeHlawka330Band3Box0720 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0720_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0720_18_valid : leaf_relativeHlawka330Band3Box0720_18.Valid model_relativeHlawka330Band3Box0720 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0720) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band3Box0720_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0720 : tree_relativeHlawka330Band3Box0720.Valid model_relativeHlawka330Band3Box0720 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0720_0_valid,⟨leaf_relativeHlawka330Band3Box0720_1_valid,⟨leaf_relativeHlawka330Band3Box0720_2_valid,leaf_relativeHlawka330Band3Box0720_3_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0720_4_valid⟩,⟨leaf_relativeHlawka330Band3Box0720_5_valid,leaf_relativeHlawka330Band3Box0720_6_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0720_7_valid,leaf_relativeHlawka330Band3Box0720_8_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0720_9_valid,leaf_relativeHlawka330Band3Box0720_10_valid⟩,leaf_relativeHlawka330Band3Box0720_11_valid⟩,⟨leaf_relativeHlawka330Band3Box0720_12_valid,leaf_relativeHlawka330Band3Box0720_13_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0720_14_valid,leaf_relativeHlawka330Band3Box0720_15_valid⟩,leaf_relativeHlawka330Band3Box0720_16_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0720_17_valid,leaf_relativeHlawka330Band3Box0720_18_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0720 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(2233/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0720.orders model_relativeHlawka330Band3Box0720.signs := by
    simpa only [model_relativeHlawka330Band3Box0720,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0720.orders model_relativeHlawka330Band3Box0720.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0720.orders model_relativeHlawka330Band3Box0720.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0720.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0720_0_valid
    · exact cap_relativeHlawka330Band3Box0720_1_valid
    · exact cap_relativeHlawka330Band3Box0720_2_valid
    · exact cap_relativeHlawka330Band3Box0720_3_valid
    · exact cap_relativeHlawka330Band3Box0720_4_valid
    · exact cap_relativeHlawka330Band3Box0720_5_valid
    · exact cap_relativeHlawka330Band3Box0720_6_valid
    · exact cap_relativeHlawka330Band3Box0720_7_valid
    · exact cap_relativeHlawka330Band3Box0720_8_valid
    · exact cap_relativeHlawka330Band3Box0720_9_valid
  have hExtra : model_relativeHlawka330Band3Box0720.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0720.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0720,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0720.signs i (model_relativeHlawka330Band3Box0720.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0720 p (279/80 : ℝ) (2233/640:ℚ) (2233/1593:ℚ) supportGridRelative2233d640n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2233d640n64,support_relativeHlawka330Band3Box0720,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0720 valid_relativeHlawka330Band3Box0720
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (279/80 : ℝ)≤p) (hb : p≤(2233/640 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0720 p ha hb X h he ht

#print axioms solution
