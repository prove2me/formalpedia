-- Prove2me | solution 1 for Hlawka330.b3r36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:32:15.751385+00:00
-- url     : https://prove2.me/submissions/df904382-5fec-41e2-b0ef-75503fee2353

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

def gridExponentsRelative1111d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220152606569, 10220152606572), (10441679729381, 10441679729384), (10664568928571, 10664568928574),
  (10888808061431, 10888808061434), (11114385271038, 11114385271041), (11341288975464, 11341288975467), (11569507857551, 11569507857554),
  (11799030855205, 11799030855208), (12029847152172, 12029847152175), (12261946169273, 12261946169276), (12495317556064, 12495317556067),
  (12729951182899, 12729951182902), (12965837133369, 12965837133372), (13202965697091, 13202965697094), (13441327362839, 13441327362842),
  (13680912811980, 13680912811983), (13921712912210, 13921712912213), (14163718711568, 14163718711571), (14406921432712, 14406921432715),
  (14651312467448, 14651312467451), (14896883371485, 14896883371488), (15143625859424, 15143625859427), (15391531799945, 15391531799948),
  (15640593211205, 15640593211208), (15890802256413, 15890802256416), (16142151239594, 16142151239597), (16394632601519, 16394632601522),
  (16648238915791, 16648238915794), (16902962885095, 16902962885098), (17158797337583, 17158797337586), (17415735223403, 17415735223406),
  (17673769611362, 17673769611365), (17932893685705, 17932893685708), (18193100743024, 18193100743027), (18454384189274, 18454384189277),
  (18716737536902, 18716737536905), (18980154402076, 18980154402079), (19244628502011, 19244628502014), (19510153652398, 19510153652401),
  (19776723764915, 19776723764918), (20044332844826, 20044332844829), (20312974988662, 20312974988665), (20582644381987, 20582644381990),
  (20853335297227, 20853335297230), (21125042091586, 21125042091589), (21397759205017, 21397759205020), (21671481158269, 21671481158272),
  (21946202550993, 21946202550996), (22221918059913, 22221918059916), (22498622437048, 22498622437051), (22776310507999, 22776310508002),
  (23054977170280, 23054977170283), (23334617391713, 23334617391716), (23615226208860, 23615226208863), (23896798725510, 23896798725513),
  (24179330111210, 24179330111213), (24462815599842, 24462815599845), (24747250488238, 24747250488241), (25032630134842, 25032630134845),
  (25318949958402, 25318949958405), (25606205436711, 25606205436714), (25894392105378, 25894392105381), (26183505556633, 26183505556636),
  (26473541438169, 26473541438172)
]

def supportGridRelative1111d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1111d320n64[i.val]!⟩

theorem supportGridValidRelative1111d320n64 : supportGridRelative1111d320n64.Valid (1111/791:ℚ) (1111/791:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (111/32 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (552976285417/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1514236301377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3052976285417/2500000000000 : ℝ) ^ (111/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3052976285417/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(111/32:ℚ)) ⟨3052976285417, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2745228288609/2000000000000 : ℝ) ^ (111/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2745228288609/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(111/32:ℚ)) ⟨2745228288609, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (111/32 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(321996403/255300000:ℚ),(448597707/212750000:ℚ),(727283/1000000:ℚ),(552976285417/2500000000000:ℚ),(1514236301377/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0360_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005023/10000000000000:ℚ),(84953/50000000:ℚ),(84953/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0360_0_valid : cap_relativeHlawka330Band3Box0360_0.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0360_0) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(1842241733/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0360_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(311899873353/312500000000:ℚ),(1706231/100000000:ℚ),(169817/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0360_1_valid : cap_relativeHlawka330Band3Box0360_1.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0360_1) (p:=(111/32:ℚ)) (caps:=![⟨(1842241733/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0360_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005023/10000000000000:ℚ),(938069/100000000:ℚ),(84953/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0360_2_valid : cap_relativeHlawka330Band3Box0360_2.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0360_2) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0360_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(311899873353/312500000000:ℚ),(169817/100000000:ℚ),(1706231/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0360_3_valid : cap_relativeHlawka330Band3Box0360_3.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0360_3) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(81583889253/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0360_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000005023/10000000000000:ℚ),(84953/50000000:ℚ),(938069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0360_4_valid : cap_relativeHlawka330Band3Box0360_4.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0360_4) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(81583889253/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0360_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9980795942523/10000000000000:ℚ),(1706231/100000000:ℚ),(937579/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0360_5_valid : cap_relativeHlawka330Band3Box0360_5.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0360_5) (p:=(111/32:ℚ)) (caps:=![⟨(1842241733/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(81583889253/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0360_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9980795942523/10000000000000:ℚ),(937579/100000000:ℚ),(1706231/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0360_6_valid : cap_relativeHlawka330Band3Box0360_6.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0360_6) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0360_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(938069/100000000:ℚ),(938069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0360_7_valid : cap_relativeHlawka330Band3Box0360_7.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0360_7) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(81583889253/10000000000000:ℚ),(81583889253/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0360 : ChartReplay 64 54 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1111d320n64 (by decide) (1111/791:ℚ) 554871154749064919161057273702771336294571155294264146305946065771278476423039513471757095040931089034600372076489106418267305295650826736224757394460844092154103710482874083033976080588593444252561471741273693217236728112011231344053538480308033381384289886328297205812477430423485790442095158543165368282610006280854974188879046669344224083290331805207033156041748401086041012128157504346830112888203252857528435507300067852007970639837271347508392213125614814245350930208164702413089622431186248455358983428977444941688995520434280259356985062243211983406829634161614589366298189752146885388743590225622898947428639465001376903721334515205855965559817122103203877717235697477340963695001039971230211209152516565299356755822306537043290738530781482713873105808320424546212290605291530364745007595822390133577161080969470825184146094089534983320211129249717164248636907575479375649782636744729465315005370338678481592515497351839695042314747582601340870225021762662540572808115993750598095221055290038519379896009319378584747583810360804474532551481127725621646111670816383507029276913895232225000817112116242734993196506720590056592383676386699812218588341445475558579434668450339594183475433167199311286684593671004230800053353073258444608587070259564309470879542839189496710974873548403700189672407815690200117861667084945752157231226697105608930594055708715407587311492700964666526324089495203 j.val
  caps := ![cap_relativeHlawka330Band3Box0360_0,cap_relativeHlawka330Band3Box0360_1,cap_relativeHlawka330Band3Box0360_2,cap_relativeHlawka330Band3Box0360_3,cap_relativeHlawka330Band3Box0360_4,cap_relativeHlawka330Band3Box0360_5,cap_relativeHlawka330Band3Box0360_6,cap_relativeHlawka330Band3Box0360_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0360_0 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3965282078627531031702657404820483859451766144694266623586731905419850176150139727550473812019159190459618413762467839098481271980308994251747590807544606634644519012753763752305950382058347992597844272892096529410499490865203997784657359339704576 (-1943293292778044437187477/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0360_1 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3962729218883130424457601794057380708190621770213323603957644253370677040816966407737609341153612832267480189152606618528008041873328173985796466854516017689781629852231481674432640184476495400174280507629750132611732812113524402757762895942701312 (-1942042178895235277020677/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0360_2 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3962634981085402746275697017795086091325873559012939204294398445868731415056500261628993615528299135034970083119500171604475002260957302571580041428973364760986358297032675743253740429081042508720488616259084080652159369503515011270688809450918144 (-38839920061025405337/8510000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0360_3 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3964907627942034619482894691732974939901112950181548289380989556193085622150354329513590976197150584907401847932178962206451648911280877619320469827608576089106836255538090935742176702899026526821092492180463661590173651855489043386828192048279680 (-1943109778493039571/425500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0360_4 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3961500454895352070055246330427983621529144971100129885630366465158538268048217065660886326121693202801064000847679982342919826981935818106560462902314160741030496102194536904704012025272983231141500832425078013275200697303127825134739909823553664 (-121340002206196289853919/26593750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0360_5 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3965398508410792277940721949090104656001466988615553925163034067093345158340977851262944492655073141258530813372860725975988283275651911212648558124613900261417911474873838089615221215414147201995599891653392605465650761038442682029655090944200962 (-971675186417325520412477/212750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0360_6 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3964192952238872689536235645606078131287771828921704988197910013967511558381238815703341842916509123108113290071267063975990327483840962790725854034226769440584596159200064844081395820587721556800096680345442993621905318901045958322765991967904002 (-1942759526037583219999977/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0360_7 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3965169451696250203896574337601809733799798610079567104774365581376008628903579718354369185799668247285394253381429821987181344194617758083929823893997572361094045646638068311227155341299644719953122137688962010613890427514797890468854601442410626 (-971619047820604434168727/212750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0360_8 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3960086419084679768982664030487246288143873536445843880523286735924581082726036939631955020330221441803254219564899261411101393608354949629790025499132709460035049258211278787430677027896951258797660709414875542847820802265347197248102590109032578 (-1940747015078093550237273/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0360_9 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3962226695436045555145744013974097725175820221401823571765357913049105829153295808796759790595241642706669899132500644884378730706125542326221001035327676568905519509046472482447676458214203293253680276593158519355931568016320655527768719949852802 (-1941795932671902095099977/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0360_10 : ReplayLeaf 54 8 := (decodeReplayLeaf 16 3962934859406362531189293174642769840717792329695050269858270830436034049732122563338570166657557977411934584025500682959922921985291326625481525550535125702168584247302320188989907254445066394752782307436404961498156121472908001285867897796522114 (-1942143022824841372699977/425500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0360 : ChartTree 54 8 :=
  .split 0 true
    (.split 1 true
      (.split 2 false
        (.split 0 false
          (.split 2 true
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0360_0)
              (.leaf leaf_relativeHlawka330Band3Box0360_1))
            (.leaf leaf_relativeHlawka330Band3Box0360_2))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0360_3)
            (.leaf leaf_relativeHlawka330Band3Box0360_4)))
        (.leaf leaf_relativeHlawka330Band3Box0360_5))
      (.leaf leaf_relativeHlawka330Band3Box0360_6))
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band3Box0360_7)
          (.leaf leaf_relativeHlawka330Band3Box0360_8))
        (.leaf leaf_relativeHlawka330Band3Box0360_9))
      (.leaf leaf_relativeHlawka330Band3Box0360_10))

private theorem support_relativeHlawka330Band3Box0360 : ∀ j, ((model_relativeHlawka330Band3Box0360.support j).witness).Valid supportGridRelative1111d320n64 (1111/791:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0360_0_valid : leaf_relativeHlawka330Band3Box0360_0.Valid model_relativeHlawka330Band3Box0360 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0360) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0360_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0360_1_valid : leaf_relativeHlawka330Band3Box0360_1.Valid model_relativeHlawka330Band3Box0360 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0360) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0360_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0360_2_valid : leaf_relativeHlawka330Band3Box0360_2.Valid model_relativeHlawka330Band3Box0360 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0360) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0360_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0360_3_valid : leaf_relativeHlawka330Band3Box0360_3.Valid model_relativeHlawka330Band3Box0360 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0360) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0360_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0360_4_valid : leaf_relativeHlawka330Band3Box0360_4.Valid model_relativeHlawka330Band3Box0360 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0360) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0360_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0360_5_valid : leaf_relativeHlawka330Band3Box0360_5.Valid model_relativeHlawka330Band3Box0360 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0360) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0360_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0360_6_valid : leaf_relativeHlawka330Band3Box0360_6.Valid model_relativeHlawka330Band3Box0360 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0360) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0360_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0360_7_valid : leaf_relativeHlawka330Band3Box0360_7.Valid model_relativeHlawka330Band3Box0360 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0360) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band3Box0360_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0360_8_valid : leaf_relativeHlawka330Band3Box0360_8.Valid model_relativeHlawka330Band3Box0360 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0360) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0360_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0360_9_valid : leaf_relativeHlawka330Band3Box0360_9.Valid model_relativeHlawka330Band3Box0360 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0360) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0360_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0360_10_valid : leaf_relativeHlawka330Band3Box0360_10.Valid model_relativeHlawka330Band3Box0360 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0360) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0360_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0360 : tree_relativeHlawka330Band3Box0360.Valid model_relativeHlawka330Band3Box0360 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0360_0_valid,leaf_relativeHlawka330Band3Box0360_1_valid⟩,leaf_relativeHlawka330Band3Box0360_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0360_3_valid,leaf_relativeHlawka330Band3Box0360_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0360_5_valid⟩,leaf_relativeHlawka330Band3Box0360_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0360_7_valid,leaf_relativeHlawka330Band3Box0360_8_valid⟩,leaf_relativeHlawka330Band3Box0360_9_valid⟩,leaf_relativeHlawka330Band3Box0360_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0360 (p : ℝ) (hpa : (111/32 : ℝ)≤p) (hpb : p≤(1111/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (321996403/255300000 : ℝ) (448597707/212750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0360.orders model_relativeHlawka330Band3Box0360.signs := by
    simpa only [model_relativeHlawka330Band3Box0360,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0360.orders model_relativeHlawka330Band3Box0360.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0360.orders model_relativeHlawka330Band3Box0360.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0360.caps j).Valid (111/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0360_0_valid
    · exact cap_relativeHlawka330Band3Box0360_1_valid
    · exact cap_relativeHlawka330Band3Box0360_2_valid
    · exact cap_relativeHlawka330Band3Box0360_3_valid
    · exact cap_relativeHlawka330Band3Box0360_4_valid
    · exact cap_relativeHlawka330Band3Box0360_5_valid
    · exact cap_relativeHlawka330Band3Box0360_6_valid
    · exact cap_relativeHlawka330Band3Box0360_7_valid
  have hExtra : model_relativeHlawka330Band3Box0360.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0360.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0360,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0360.signs i (model_relativeHlawka330Band3Box0360.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0360 p (111/32 : ℝ) (1111/320:ℚ) (1111/791:ℚ) supportGridRelative1111d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1111d320n64,support_relativeHlawka330Band3Box0360,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0360 valid_relativeHlawka330Band3Box0360
private def cap_relativeHlawka330Band3Box0361_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005023/10000000000000:ℚ),(30701/100000000:ℚ),(84953/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0361_0_valid : cap_relativeHlawka330Band3Box0361_0.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0361_0) (p:=(111/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(665593099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(665593099/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0361_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(156222811447/156250000000:ℚ),(38639/12500000:ℚ),(84949/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0361_2_valid : cap_relativeHlawka330Band3Box0361_2.Valid (111/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0361_2) (p:=(111/32:ℚ)) (caps:=![⟨(665593099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(665593099/10000000000000:ℚ),(1842241733/2500000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1842241733/2500000000000:ℚ),(1842241733/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0361 : ChartReplay 64 98 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1111d320n64 (by decide) (1111/791:ℚ) 31121816573663894953017638043072339323990153476660209902179095152387502017684532794624734019384799747584811634711182562489579607446221500160581568073895161530039740422642719226481972417660971422063274257674628555269745046621305009571001735415531682398224695248387349705428311118508968675299869702497388807423256002722380421905699278938501673394959600388346270377351878125532710460601774440181017054023711619064381281944580349973636731335828182081797215813910783687718201706478381979862831287266334466153821640165702426449313643012470483797231647460930159129132288156611919988369591696274920241366926489841692012977762619974090733202938746286914745776392062092861703383188026288792968453925680302924512412516656421202765142260499126866646851457027290700018826568554500287488827348801628410667949393632719210101345616517506547277177272996536028892708877409513992208527651583657877330929587528325327689427208211597184464619715316984193053427825837751894210839390163488718910667700964292311169820284525770934038950891553164501771264263894763988574649457687132788346329792315633714914881398993806982737934604466959569150758785703242446860685103107979106716564671192015155214363756784290673789966966029390175649491910671706498787451766506909238039997447264156296727444793800318349519582968613270787534632415871557309075963012704954524402964296153155947564468546964870166129698648343824539199523689095496179698909462189386500261950443876188766654456502970962846861755252668292815257084847704178109676065422523143296034562469718513364843576211258517990253026147420893888899628583079079412514593977444603103107178349724866016804266766035025391912104036959315737821100950030112040842845822259275228560830114407676873930310956653006863591694280464163650248453758728322251551153076478457536472706084900653167731288541592526115495476647164270227316066030995455944123435018403406261609047848874969094729144797322068796202370976237255926338267781013026880443541867568853468788418873278708728551655259486730704417995644147213791695271139406556002579657583584017917570346461373974658028200540265975803841056596156315603959938208396820098414143432352467278234198681667625903020348881031731238294750481163810441695571831921667231527169776236873394313924133656254793174217913805419525036744162613606055866686774642126046632398699773444630762397882032752391797842644038302477702447164313757349677633658603318107736860247315616360910759632170458445573564829732478951956266031637030136038757529646238205305654274967998744492091356707878699099318092904243467521 j.val
  caps := ![cap_relativeHlawka330Band3Box0361_0,cap_relativeHlawka330Band3Box0360_0,cap_relativeHlawka330Band3Box0361_2,cap_relativeHlawka330Band3Box0360_3,cap_relativeHlawka330Band3Box0360_1,cap_relativeHlawka330Band3Box0360_2,cap_relativeHlawka330Band3Box0360_5,cap_relativeHlawka330Band3Box0360_6,cap_relativeHlawka330Band3Box0360_4,cap_relativeHlawka330Band3Box0360_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0361_0 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3964302870289289487652935331695987391039665214195683573966094684450796128040109758125027009118352547067436020104168311768600276500904515328741906377904011143737474616463603445499634467229435560059277774960439135939078468301854454958007340330983553 (-9714067073187567621/2127500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_1 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3965619308248087417341476390168473060186693786100426740334172617015542177417035797701644233835076699806268926782816613139533082744267242135770579329191649456116219212699072047769165899064491473345478552828797739852438350684505433035849942273020162 (-1943458561246262211737477/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_2 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3961735241934797330663220961322656202893952442021885970279410051832525743067632467434765135315366794459359961052775645630175309425555255371696052175526033456143830034140125755215017463562740630793277157533195430114342449878660986869554049450692865 (-1941555052094662797650181/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_3 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3964795209386204898098011580293778158855830204553003746778481813147059538640759468955056993039640117400703772482352223753560784991910000372396646513831377532138561437513305549320611688082139868480391029229184115666900961735792867765021767251972353 (-1943054682563521706800181/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_4 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3961519417061395545171915217739158987163978464063048969433693867915706181859964762652603165383435811992618863645067437665786747533879913579169468235971034598249904224044314347153533165856925565930299696462882590795544094324592692977976500246204673 (-1941449308080819835837477/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_5 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3964917187165849992382205108270467741743801849376392292240581191815623227703107884107123453031450479117635648364757266234436905498457076282969383592180698090654814418638524916944198115422002282119115689144603556873459553198406756446203751070363776 (-1943114468271142095562523/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_6 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3964360355866841654970215192955187984111204353853008692311999190553453642393627042349585220400826193122992341344014441934421598989443814517319123027728334396963346987742004552802840269278731071449315614782589206175235778219122917782175589556109440 (-1942841609403703489800181/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_7 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3963233435380753798489751412518267500587411157538540557389640511020593231236947860382204537847360041101883513974187765361224931038970871218089749936660115948623471667550675517629593445122217293597621569308129092822020255284483689264232079018348804 (-1942289341827005671750181/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_8 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3964976938826432073487327537862232647242667290229504136874622019796613377499984128958853024735959794934790880999963191494037834306685944405919797764445217599086440191370063222057710999735359051926287518220333413362947806766738438593594318180241665 (-1943143727665034442824931/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_9 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3964998844295721658461126695009513567791689068131299072012612661218548320814608568613539175070961156921989950263211156047155730792890391713050385015363600063479758527880071057243388753985927021960938783782683444044500671330989989638308877975605508 (-971577245966385081050079/212750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_10 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3965548799204845727804338122175214173635317969509716257944048866444603586748099763642730687357134367483044658760487891538180174859780095919085068278210495604602164520039651793425209796219825653531208063125986949733110034445037997522890364283461762 (-971711992400596938637477/212750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_11 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3964649841462181641488124178776898709093625191485788118890163120864047877433161119799127875620391133201418463001745678494169068490121161770004599017699515539015112904262036948860190145768907726346177144759869466032545340832440878349127963243835522 (-1942983452862988401362681/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_12 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3965091336949046346955350734661202876440898709080754281893386128219525839937299962187732925600830271564816877563078842979099694451065855071523073376592064312856182240366787770959253167667295855804626524004719766349331647176257090689514785620803714 (-971599909189504238068727/212750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0361_13 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3965492042941372200591382810189534912587201763728179972053172920175510577656245762387249665581890469182072985669393846517352500254934861047868075181198127890160879955542636585495935803084541779997821639108971373386683955984299647521228830716645641 (-38867924039202375957/8510000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0361 : ChartTree 98 10 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band3Box0361_0)
                (.leaf leaf_relativeHlawka330Band3Box0361_1))
              (.leaf leaf_relativeHlawka330Band3Box0361_2))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0361_3)
              (.leaf leaf_relativeHlawka330Band3Box0361_4)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0361_5)
              (.leaf leaf_relativeHlawka330Band3Box0361_6))
            (.leaf leaf_relativeHlawka330Band3Box0361_7)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0361_8)
          (.leaf leaf_relativeHlawka330Band3Box0361_9)))
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0361_10)
          (.leaf leaf_relativeHlawka330Band3Box0361_11))
        (.leaf leaf_relativeHlawka330Band3Box0361_12)))
    (.leaf leaf_relativeHlawka330Band3Box0361_13)

private def supportIndex_relativeHlawka330Band3Box0361 {n : ℕ} (start : ℕ) (h : start+n≤98)
    (j : Fin n) : Fin 98 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0361_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0361.support (supportIndex_relativeHlawka330Band3Box0361 0 (by decide) j)).witness).Valid supportGridRelative1111d320n64 (1111/791:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0361_through98 : ∀ j : Fin 34, ((model_relativeHlawka330Band3Box0361.support (supportIndex_relativeHlawka330Band3Box0361 64 (by decide) j)).witness).Valid supportGridRelative1111d320n64 (1111/791:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0361 : ∀ j, ((model_relativeHlawka330Band3Box0361.support j).witness).Valid supportGridRelative1111d320n64 (1111/791:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0361 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0361_through64 a
    rwa [hEq] at hValid
  by_cases ht98 : j.val<98
  · let a : Fin 34 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0361 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0361_through98 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0361_0_valid : leaf_relativeHlawka330Band3Box0361_0.Valid model_relativeHlawka330Band3Box0361 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0361_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_1_valid : leaf_relativeHlawka330Band3Box0361_1.Valid model_relativeHlawka330Band3Box0361 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0361_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_2_valid : leaf_relativeHlawka330Band3Box0361_2.Valid model_relativeHlawka330Band3Box0361 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0361_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_3_valid : leaf_relativeHlawka330Band3Box0361_3.Valid model_relativeHlawka330Band3Box0361 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0361_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_4_valid : leaf_relativeHlawka330Band3Box0361_4.Valid model_relativeHlawka330Band3Box0361 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0361_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_5_valid : leaf_relativeHlawka330Band3Box0361_5.Valid model_relativeHlawka330Band3Box0361 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0361_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_6_valid : leaf_relativeHlawka330Band3Box0361_6.Valid model_relativeHlawka330Band3Box0361 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0361_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_7_valid : leaf_relativeHlawka330Band3Box0361_7.Valid model_relativeHlawka330Band3Box0361 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0361_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_8_valid : leaf_relativeHlawka330Band3Box0361_8.Valid model_relativeHlawka330Band3Box0361 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0361_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_9_valid : leaf_relativeHlawka330Band3Box0361_9.Valid model_relativeHlawka330Band3Box0361 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0361_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_10_valid : leaf_relativeHlawka330Band3Box0361_10.Valid model_relativeHlawka330Band3Box0361 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0361_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_11_valid : leaf_relativeHlawka330Band3Box0361_11.Valid model_relativeHlawka330Band3Box0361 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0361_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_12_valid : leaf_relativeHlawka330Band3Box0361_12.Valid model_relativeHlawka330Band3Box0361 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0361_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0361_13_valid : leaf_relativeHlawka330Band3Box0361_13.Valid model_relativeHlawka330Band3Box0361 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0361) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band3Box0361_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0361 : tree_relativeHlawka330Band3Box0361.Valid model_relativeHlawka330Band3Box0361 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0361_0_valid,leaf_relativeHlawka330Band3Box0361_1_valid⟩,leaf_relativeHlawka330Band3Box0361_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0361_3_valid,leaf_relativeHlawka330Band3Box0361_4_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0361_5_valid,leaf_relativeHlawka330Band3Box0361_6_valid⟩,leaf_relativeHlawka330Band3Box0361_7_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0361_8_valid,leaf_relativeHlawka330Band3Box0361_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0361_10_valid,leaf_relativeHlawka330Band3Box0361_11_valid⟩,leaf_relativeHlawka330Band3Box0361_12_valid⟩⟩,leaf_relativeHlawka330Band3Box0361_13_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0361 (p : ℝ) (hpa : (111/32 : ℝ)≤p) (hpb : p≤(1111/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (321996403/255300000 : ℝ) (448597707/212750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0361.orders model_relativeHlawka330Band3Box0361.signs := by
    simpa only [model_relativeHlawka330Band3Box0361,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0361.orders model_relativeHlawka330Band3Box0361.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0361.orders model_relativeHlawka330Band3Box0361.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0361.caps j).Valid (111/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0361_0_valid
    · exact cap_relativeHlawka330Band3Box0360_0_valid
    · exact cap_relativeHlawka330Band3Box0361_2_valid
    · exact cap_relativeHlawka330Band3Box0360_3_valid
    · exact cap_relativeHlawka330Band3Box0360_1_valid
    · exact cap_relativeHlawka330Band3Box0360_2_valid
    · exact cap_relativeHlawka330Band3Box0360_5_valid
    · exact cap_relativeHlawka330Band3Box0360_6_valid
    · exact cap_relativeHlawka330Band3Box0360_4_valid
    · exact cap_relativeHlawka330Band3Box0360_7_valid
  have hExtra : model_relativeHlawka330Band3Box0361.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0361.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0361,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0361.signs i (model_relativeHlawka330Band3Box0361.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0361 p (111/32 : ℝ) (1111/320:ℚ) (1111/791:ℚ) supportGridRelative1111d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1111d320n64,support_relativeHlawka330Band3Box0361,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0361 valid_relativeHlawka330Band3Box0361
private def model_relativeHlawka330Band3Box0362 : ChartReplay 64 63 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1111d320n64 (by decide) (1111/791:ℚ) 27359689309871953053300158135875575868924804427312109341050794594335942990927837942079961522146001945722982297218209268822557218024085108818874358988508971027483757308645670073038614450790975286927358508359198622738882134105281373608323238993306121486583305959925015179043837429389795652136434480250290348978193338487054479260615439210487167781961455586452484956007247828341399465379233330111638429333910125707025715600333666712477859683060133970106248022636819135419976208527501620047915269332743712196281603746622939714802578408662622353181361197195046788727473072755769159421518362907397048916865166498136223281846087282971388779380638424419341077701947377166833060203271242734467256688253026621521664274699975410578791658497413224933981437388693642038489424929911897843942195607460220238438293919790325048518576940716479547213513939127227077360947785953494782624530334423913861125830104441151747614499270444977930759209041278214336625773486320317193576820236841999538693229737708346933921547514104027993776802789852705992116869193537838326992944873655289630197705227657452766992868370161839186886062932956258261638489331730233053271543932303564874387277871078009344261008334865653174618082185012891932518276324062237662321527332409954975122028272276886623158637266918172930339196417748293447013947633772922620799252813580261799403319635938806666917324491154951045115171476788435290178668225103416418593687156667895968028958002683193731069955648816376077153657528612809508129934671858771099831923967721778768458721320831291065506053737427226592900726498978641057254752295401595004468943387347286149080949313830139549905867451089 j.val
  caps := ![cap_relativeHlawka330Band3Box0360_0,cap_relativeHlawka330Band3Box0360_1,cap_relativeHlawka330Band3Box0360_2,cap_relativeHlawka330Band3Box0360_3,cap_relativeHlawka330Band3Box0360_4,cap_relativeHlawka330Band3Box0360_6,cap_relativeHlawka330Band3Box0360_5,cap_relativeHlawka330Band3Box0360_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0362_0 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3965605659656045089749551673615632319008403172289142694697147217776555364236660341778871593147196982253217515766637718899394781266453552871994415358228564192101510667181006544173936064036680991225926395179316679296438278323770220727110532296528128 (-3886903762617887811/851000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0362_1 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3961681507115363686530537983624714501096379252471996867564536059963741263218194405324207660234474154021765361029700131888793519168559161937217066556482630583155189421025172198456253061426493495132185430656850285213600074896585714495500168333021440 (-19415287394452586769/4255000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0362_2 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3965596621370856532530967724226442792887790123921658077238577755327952375605600478489136425822223959398525359136113290912677137745577074343771363810016543633976715458277570446547724284808104481865368290541834564726457443438024427201318947081867520 (-971723723488219121168829/212750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0362_3 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3965386136118387526333942007817586365350504658779835103737556531844441038411778745549225529531384476528976603689345351300580270376554628922714077712905753691408127904465465334566294964773781679883994419606615006148576871772409942300256051884109954 (-1943344286966883116250181/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0362_4 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3964834540252586027829060942038428866647424857767480631481405914554193721142467516384150509210328763030486588903437172690092709050456617583614764099155750562423477413256984790330473076084207273049466903921238765465420100920054657071728404168626436 (-1943073971337128568749977/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0362_5 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3965177760667359663670578375028619076608938158860615332825475268998597282205676967922977773852836715739615487646763967509361612893055142072781798847938919675434454093300679792200133983466414554275655210742424943092725070420168610596040455576080512 (-971621082508606350812477/212750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0362_6 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3961795696862527118753935431356089845900645837737747037928340669499795685148414424228740818910189339020487378676947943867828437644147869389760225909257426894232239409026835514773186142571890113634004307541248784413885245265724317388286748706570368 (-1941584682533890037112523/425500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0362_7 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3965166352111416356904083440219516108304707229817348423118446038943318204357145511804654720568574140344875030610754225793085061805397693797954853510247468930498796605050388725457268095641063806775683346815694392784808910519222513886642535295676544 (-971618287477509934700079/212750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0362_8 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3964821178176789086289128353900852740664607354140093786304350827908682976500523313840545503212856560540317849130727023209011182142452660415828440433809115852632075268619251579763360700866665415522296170234463697594148459543848273839918102667575424 (-971533715889072385699977/212750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0362_9 : ReplayLeaf 63 8 := (decodeReplayLeaf 16 3965060809945470999822364332720691520801626242255820872947136972186323031685779224920567745322994871479426560504601509342190250892055309057213636568619967251201695186762059741692601805783087382778467492050254685713936040341263825344744219061440775 (-1943184852396738321552501/425500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0362 : ChartTree 63 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0362_0)
              (.leaf leaf_relativeHlawka330Band3Box0362_1))
            (.leaf leaf_relativeHlawka330Band3Box0362_2))
          (.leaf leaf_relativeHlawka330Band3Box0362_3))
        (.leaf leaf_relativeHlawka330Band3Box0362_4))
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0362_5)
            (.leaf leaf_relativeHlawka330Band3Box0362_6))
          (.leaf leaf_relativeHlawka330Band3Box0362_7))
        (.leaf leaf_relativeHlawka330Band3Box0362_8)))
    (.leaf leaf_relativeHlawka330Band3Box0362_9)

private theorem support_relativeHlawka330Band3Box0362 : ∀ j, ((model_relativeHlawka330Band3Box0362.support j).witness).Valid supportGridRelative1111d320n64 (1111/791:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0362_0_valid : leaf_relativeHlawka330Band3Box0362_0.Valid model_relativeHlawka330Band3Box0362 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0362) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0362_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0362_1_valid : leaf_relativeHlawka330Band3Box0362_1.Valid model_relativeHlawka330Band3Box0362 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0362) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0362_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0362_2_valid : leaf_relativeHlawka330Band3Box0362_2.Valid model_relativeHlawka330Band3Box0362 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0362) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0362_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0362_3_valid : leaf_relativeHlawka330Band3Box0362_3.Valid model_relativeHlawka330Band3Box0362 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0362) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0362_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0362_4_valid : leaf_relativeHlawka330Band3Box0362_4.Valid model_relativeHlawka330Band3Box0362 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0362) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0362_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0362_5_valid : leaf_relativeHlawka330Band3Box0362_5.Valid model_relativeHlawka330Band3Box0362 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0362) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0362_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0362_6_valid : leaf_relativeHlawka330Band3Box0362_6.Valid model_relativeHlawka330Band3Box0362 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0362) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0362_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0362_7_valid : leaf_relativeHlawka330Band3Box0362_7.Valid model_relativeHlawka330Band3Box0362 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0362) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0362_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0362_8_valid : leaf_relativeHlawka330Band3Box0362_8.Valid model_relativeHlawka330Band3Box0362 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0362) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0362_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0362_9_valid : leaf_relativeHlawka330Band3Box0362_9.Valid model_relativeHlawka330Band3Box0362 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0362) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band3Box0362_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0362 : tree_relativeHlawka330Band3Box0362.Valid model_relativeHlawka330Band3Box0362 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0362_0_valid,leaf_relativeHlawka330Band3Box0362_1_valid⟩,leaf_relativeHlawka330Band3Box0362_2_valid⟩,leaf_relativeHlawka330Band3Box0362_3_valid⟩,leaf_relativeHlawka330Band3Box0362_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0362_5_valid,leaf_relativeHlawka330Band3Box0362_6_valid⟩,leaf_relativeHlawka330Band3Box0362_7_valid⟩,leaf_relativeHlawka330Band3Box0362_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0362_9_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0362 (p : ℝ) (hpa : (111/32 : ℝ)≤p) (hpb : p≤(1111/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (321996403/255300000 : ℝ) (448597707/212750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0362.orders model_relativeHlawka330Band3Box0362.signs := by
    simpa only [model_relativeHlawka330Band3Box0362,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0362.orders model_relativeHlawka330Band3Box0362.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0362.orders model_relativeHlawka330Band3Box0362.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0362.caps j).Valid (111/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0360_0_valid
    · exact cap_relativeHlawka330Band3Box0360_1_valid
    · exact cap_relativeHlawka330Band3Box0360_2_valid
    · exact cap_relativeHlawka330Band3Box0360_3_valid
    · exact cap_relativeHlawka330Band3Box0360_4_valid
    · exact cap_relativeHlawka330Band3Box0360_6_valid
    · exact cap_relativeHlawka330Band3Box0360_5_valid
    · exact cap_relativeHlawka330Band3Box0360_7_valid
  have hExtra : model_relativeHlawka330Band3Box0362.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0362.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0362,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0362.signs i (model_relativeHlawka330Band3Box0362.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0362 p (111/32 : ℝ) (1111/320:ℚ) (1111/791:ℚ) supportGridRelative1111d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1111d320n64,support_relativeHlawka330Band3Box0362,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0362 valid_relativeHlawka330Band3Box0362
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (111/32 : ℝ)≤p) (hb : p≤(1111/320 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (321996403/255300000 : ℝ) (448597707/212750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0360 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0361 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0362 p ha hb X h he ht

#print axioms solution
