-- Prove2me | solution 1 for Hlawka330.b3r29
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:12:27.366687+00:00
-- url     : https://prove2.me/submissions/d8393bbb-bc6c-4ce3-bc7d-dfbac93b0a15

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

def gridExponentsRelative139d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109863511595, 10109863511598), (10220071668478, 10220071668481), (10330622888198, 10330622888201),
  (10441515607618, 10441515607621), (10552748282526, 10552748282529), (10664319387272, 10664319387275), (10776227414403, 10776227414406),
  (10888470874314, 10888470874317), (11001048294908, 11001048294911), (11113958221262, 11113958221265), (11227199215305, 11227199215308),
  (11340769855502, 11340769855505), (11454668736545, 11454668736548), (11568894469059, 11568894469062), (11683445679304, 11683445679307),
  (11798321008895, 11798321008898), (11913519114524, 11913519114527), (12029038667690, 12029038667693), (12144878354431, 12144878354434),
  (12261036875076, 12261036875079), (12377512943984, 12377512943987), (12494305289305, 12494305289308), (12611412652740, 12611412652743),
  (12728833789309, 12728833789312), (12846567467118, 12846567467121), (12964612467143, 12964612467146), (13082967583010, 13082967583013),
  (13201631620781, 13201631620784), (13320603398752, 13320603398755), (13439881747243, 13439881747246), (13559465508409, 13559465508412),
  (13679353536037, 13679353536040), (13799544695366, 13799544695369), (13920037862895, 13920037862898), (14040831926207, 14040831926210),
  (14161925783791, 14161925783794), (14283318344867, 14283318344870), (14405008529221, 14405008529224), (14526995267034, 14526995267037),
  (14649277498726, 14649277498729), (14771854174795, 14771854174798), (14894724255660, 14894724255663), (15017886711515, 15017886711518),
  (15141340522173, 15141340522176), (15265084676927, 15265084676930), (15389118174404, 15389118174407), (15513440022426, 15513440022429),
  (15638049237876, 15638049237879), (15762944846560, 15762944846563), (15888125883080, 15888125883083), (16013591390702, 16013591390705),
  (16139340421235, 16139340421238), (16265372034901, 16265372034904), (16391685300220, 16391685300223), (16518279293889, 16518279293892),
  (16645153100666, 16645153100669), (16772305813257, 16772305813260), (16899736532204, 16899736532207), (17027444365772, 17027444365775),
  (17155428429850, 17155428429853), (17283687847837, 17283687847840), (17412221750543, 17412221750546), (17541029276087, 17541029276090),
  (17670109569798, 17670109569801), (17799461784116, 17799461784119), (17929085078498, 17929085078501), (18058978619322, 18058978619325),
  (18189141579796, 18189141579799), (18319573139869, 18319573139872), (18450272486139, 18450272486142), (18581238811767, 18581238811770),
  (18712471316391, 18712471316394), (18843969206045, 18843969206048), (18975731693069, 18975731693072), (19107757996038, 19107757996041),
  (19240047339671, 19240047339674), (19372598954762, 19372598954765), (19505412078100, 19505412078103), (19638485952389, 19638485952392),
  (19771819826181, 19771819826184), (19905412953797, 19905412953800), (20039264595261, 20039264595264), (20173374016222, 20173374016225),
  (20307740487892, 20307740487895), (20442363286973, 20442363286976), (20577241695592, 20577241695595), (20712375001236, 20712375001239),
  (20847762496685, 20847762496688), (20983403479949, 20983403479952), (21119297254207, 21119297254210), (21255443127744, 21255443127747),
  (21391840413889, 21391840413892), (21528488430958, 21528488430961), (21665386502196, 21665386502199), (21802533955714, 21802533955717),
  (21939930124439, 21939930124442), (22077574346055, 22077574346058), (22215465962947, 22215465962950), (22353604322147, 22353604322150),
  (22491988775286, 22491988775289), (22630618678533, 22630618678536), (22769493392551, 22769493392554), (22908612282441, 22908612282444),
  (23047974717697, 23047974717700), (23187580072153, 23187580072156), (23327427723934, 23327427723937), (23467517055413, 23467517055416),
  (23607847453160, 23607847453163), (23748418307895, 23748418307898), (23889229014447, 23889229014450), (24030278971707, 24030278971710),
  (24171567582581, 24171567582584), (24313094253950, 24313094253953), (24454858396627, 24454858396630), (24596859425312, 24596859425315),
  (24739096758555, 24739096758558), (24881569818709, 24881569818712), (25024278031897, 25024278031900), (25167220827964, 25167220827967),
  (25310397640446, 25310397640449), (25453807906523, 25453807906526), (25597451066990, 25597451066993), (25741326566212, 25741326566215),
  (25885433852089, 25885433852092), (26029772376024, 26029772376027), (26174341592879, 26174341592882), (26319140960948, 26319140960951),
  (26464169941915, 26464169941918)
]

def supportGridRelative139d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative139d40n128[i.val]!⟩

theorem supportGridValidRelative139d40n128 : supportGridRelative139d40n128.Valid (139/99:ℚ) (139/99:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (277/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2216310735391/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (60707202747/400000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12216310735391/10000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12216310735391/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(277/80:ℚ)) ⟨12216310735391, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6866995402033/5000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6866995402033/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(277/80:ℚ)) ⟨6866995402033, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (277/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2406344963/1911300000:ℚ),(3362896347/1592750000:ℚ),(727283/1000000:ℚ),(2216310735391/10000000000000:ℚ),(60707202747/400000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0290_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0290_0_valid : cap_relativeHlawka330Band3Box0290_0.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0290_0) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0290_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(473959/50000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0290_1_valid : cap_relativeHlawka330Band3Box0290_1.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0290_1) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0290_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(43087/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0290_2_valid : cap_relativeHlawka330Band3Box0290_2.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0290_2) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0290_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(473959/50000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0290_3_valid : cap_relativeHlawka330Band3Box0290_3.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0290_3) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0290_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961247687197/10000000000000:ℚ),(861243/50000000:ℚ),(861243/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0290_4_valid : cap_relativeHlawka330Band3Box0290_4.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0290_4) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0290_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(947417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0290_5_valid : cap_relativeHlawka330Band3Box0290_5.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0290_5) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0290_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(947417/100000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0290_6_valid : cap_relativeHlawka330Band3Box0290_6.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0290_6) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0290 : ChartReplay 128 32 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative139d40n128 (by decide) (139/99:ℚ) 777909347438367235598810985856561807847662283851766880802870353005767207041553719766299285852648494402616990489585264014706401916615800873699789690334542807338033328102584324930175105865301968708021636017408587640289374407243797738023919734699253992125440766214191248998858822704240707586431306737803166265601699238695473674739867625893425969137412421058235151038122136668875204964043693630235693140054480395226174577551913868491334742333909307045293037618302900791925945282002822226783304457279264356974005236566925283003174672794649765708776886496317211128472153836300210220767976938105004652054720301151595198629970857694172776595902549008951844815515528975190701892404413530787364238062987132186811948155407014987938846159593862482847582301916426360232179483120141063516449077868641627243666388869340696665139997342497291300 j.val
  caps := ![cap_relativeHlawka330Band3Box0290_0,cap_relativeHlawka330Band3Box0290_1,cap_relativeHlawka330Band3Box0290_2,cap_relativeHlawka330Band3Box0290_3,cap_relativeHlawka330Band3Box0290_4,cap_relativeHlawka330Band3Box0290_5,cap_relativeHlawka330Band3Box0290_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0290_0 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3953503213460367795892004551083149697111983747093974699555056959945387355172798187453347240623194701301196628548330727603508082297256214501993201084314793842698282534191353626393473401002424562776985752999596210361391239008115306477401467279495297 (-1813152918629499406073739/398187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0290_1 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3952911922071146366986492864063879736685764844097141952578935148559505991873515454927479976022366448003820139068670355905881152047096301119686450264539047906376171769565974860652194016339712495825711105352704718181721066065496169799968124316532994 (-3625763414833948927524207/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0290_2 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3952464019039162725935369844233094653798001661144130261778408661178060015486752836139077667690354721828602321007967546095855001609361448607350773011848641658455435829152255818057922568968546419830817225072066032451635195542527208810033307787575556 (-72507052019560189957467/15927500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0290_3 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3953920563441844926881279503812272729705863668576083488770935306204358619555184059108846334225552306674868102686990564040753344344192593007796609592651948455181931042999623221759961342700204903927642134855374374444876691084741700775197285397676293 (-725337723243321394813053/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0290_4 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3951557403498673577888806351389767122923858557255802484891101517248384411919892326586768413727732870146596700440712173511446229217812605324406582085697953578559616057036582857463912951987637599570449854165840744732286950858879624284112613240586501 (-3624520992378967043448537/796375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0290 : ChartTree 32 7 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band3Box0290_0)
    (.split 2 true
      (.split 1 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0290_1)
          (.leaf leaf_relativeHlawka330Band3Box0290_2))
        (.leaf leaf_relativeHlawka330Band3Box0290_3))
      (.leaf leaf_relativeHlawka330Band3Box0290_4))

private theorem support_relativeHlawka330Band3Box0290 : ∀ j, ((model_relativeHlawka330Band3Box0290.support j).witness).Valid supportGridRelative139d40n128 (139/99:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0290_0_valid : leaf_relativeHlawka330Band3Box0290_0.Valid model_relativeHlawka330Band3Box0290 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0290) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band3Box0290_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0290_1_valid : leaf_relativeHlawka330Band3Box0290_1.Valid model_relativeHlawka330Band3Box0290 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0290) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0290_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0290_2_valid : leaf_relativeHlawka330Band3Box0290_2.Valid model_relativeHlawka330Band3Box0290 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0290) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0290_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0290_3_valid : leaf_relativeHlawka330Band3Box0290_3.Valid model_relativeHlawka330Band3Box0290 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0290) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0290_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0290_4_valid : leaf_relativeHlawka330Band3Box0290_4.Valid model_relativeHlawka330Band3Box0290 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0290) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0290_4 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0290 : tree_relativeHlawka330Band3Box0290.Valid model_relativeHlawka330Band3Box0290 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0290_0_valid,⟨⟨⟨leaf_relativeHlawka330Band3Box0290_1_valid,leaf_relativeHlawka330Band3Box0290_2_valid⟩,leaf_relativeHlawka330Band3Box0290_3_valid⟩,leaf_relativeHlawka330Band3Box0290_4_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0290 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(139/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0290.orders model_relativeHlawka330Band3Box0290.signs := by
    simpa only [model_relativeHlawka330Band3Box0290,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0290.orders model_relativeHlawka330Band3Box0290.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0290.orders model_relativeHlawka330Band3Box0290.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0290.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0290_0_valid
    · exact cap_relativeHlawka330Band3Box0290_1_valid
    · exact cap_relativeHlawka330Band3Box0290_2_valid
    · exact cap_relativeHlawka330Band3Box0290_3_valid
    · exact cap_relativeHlawka330Band3Box0290_4_valid
    · exact cap_relativeHlawka330Band3Box0290_5_valid
    · exact cap_relativeHlawka330Band3Box0290_6_valid
  have hExtra : model_relativeHlawka330Band3Box0290.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0290.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0290,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0290.signs i (model_relativeHlawka330Band3Box0290.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0290 p (277/80 : ℝ) (139/40:ℚ) (139/99:ℚ) supportGridRelative139d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative139d40n128,support_relativeHlawka330Band3Box0290,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0290 valid_relativeHlawka330Band3Box0290
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (277/80 : ℝ)≤p) (hb : p≤(139/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0290 p ha hb X h he ht

#print axioms solution
