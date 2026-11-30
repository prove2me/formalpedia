-- Prove2me | solution 1 for Hlawka330.b1r52
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:48:35.4882+00:00
-- url     : https://prove2.me/submissions/953f6b35-0356-4122-9984-6c432260ac8e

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

def gridExponentsRelative271d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222418285679, 10222418285682), (10446274466941, 10446274466944), (10671555841398, 10671555841401),
  (10898250007401, 10898250007404), (11126344852597, 11126344852600), (11355828543061, 11355828543064), (11586689513006, 11586689513009),
  (11818916455000, 11818916455003), (12052498310677, 12052498310680), (12287424261904, 12287424261907), (12523683722377, 12523683722380),
  (12761266329617, 12761266329620), (13000161937351, 13000161937354), (13240360608238, 13240360608241), (13481852606939, 13481852606942),
  (13724628393501, 13724628393504), (13968678617029, 13968678617032), (14213994109652, 14213994109655), (14460565880741, 14460565880744),
  (14708385111387, 14708385111390), (14957443149108, 14957443149111), (15207731502783, 15207731502786), (15459241837798, 15459241837801),
  (15711965971387, 15711965971390), (15965895868171, 15965895868174), (16221023635873, 16221023635876), (16477341521202, 16477341521205),
  (16734841905901, 16734841905904), (16993517302951, 16993517302954), (17253360352920, 17253360352923), (17514363820452, 17514363820455),
  (17776520590885, 17776520590888), (18039823667003, 18039823667006), (18304266165900, 18304266165903), (18569841315965, 18569841315968),
  (18836542453972, 18836542453975), (19104363022279, 19104363022282), (19373296566121, 19373296566124), (19643336731003, 19643336731006),
  (19914477260181, 19914477260184), (20186711992231, 20186711992234), (20460034858703, 20460034858706), (20734439881847, 20734439881850),
  (21009921172429, 21009921172432), (21286472927602, 21286472927605), (21564089428864, 21564089428867), (21842765040071, 21842765040074),
  (22122494205517, 22122494205520), (22403271448081, 22403271448084), (22685091367424, 22685091367427), (22967948638251, 22967948638254),
  (23251838008620, 23251838008623), (23536754298311, 23536754298314), (23822692397236, 23822692397239), (24109647263905, 24109647263908),
  (24397613923935, 24397613923938), (24686587468604, 24686587468607), (24976563053448, 24976563053451), (25267535896897, 25267535896900),
  (25559501278957, 25559501278960), (25852454539921, 25852454539924), (26146391079126, 26146391079129), (26441306353741, 26441306353744),
  (26737195877585, 26737195877588)
]

def supportGridRelative271d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative271d80n64[i.val]!⟩

theorem supportGridValidRelative271d80n64 : supportGridRelative271d80n64.Valid (271/191:ℚ) (271/191:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (27/8 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (455975716821/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (78377701891/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2455975716821/2000000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2455975716821/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(27/8:ℚ)) ⟨2455975716821, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (553897304877/400000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(553897304877/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(27/8:ℚ)) ⟨553897304877, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (27/8 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(13864681/11306250:ℚ),(54502873/25125000:ℚ),(720403/1000000:ℚ),(455975716821/2000000000000:ℚ),(78377701891/500000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0520_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0520_0_valid : cap_relativeHlawka330Band1Box0520_0.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0520_0) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0520_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(212203/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0520_1_valid : cap_relativeHlawka330Band1Box0520_1.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0520_1) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0520_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(247859/12500000:ℚ),(1096849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0520_2_valid : cap_relativeHlawka330Band1Box0520_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0520_2) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0520_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0520_3_valid : cap_relativeHlawka330Band1Box0520_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0520_3) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0520_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(247859/12500000:ℚ),(212069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0520_4_valid : cap_relativeHlawka330Band1Box0520_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0520_4) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0520_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9955762673881/10000000000000:ℚ),(1981629/100000000:ℚ),(1981629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0520_5_valid : cap_relativeHlawka330Band1Box0520_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0520_5) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0520_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(212069/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0520_6_valid : cap_relativeHlawka330Band1Box0520_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0520_6) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0520_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(1096849/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0520_7_valid : cap_relativeHlawka330Band1Box0520_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0520_7) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0520 : ChartReplay 64 106 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n64 (by decide) (271/191:ℚ) 42298647720634371973607290479409099584484436056621735050916647501763407773627592916256215420039981551126649511134548674930921585976112996513644206648729313318929598885929390674281066082438743833924618464782592224075407149437790048944252464916575178192825718157187604419593829728785344717649811500519967556918986173299875225794867548178517546258723197774655680417839246629596190445715558424027979444378630532519667268317788005277932785481613859534124874424340469795493606657368809000225719599015415176970892886084958450530471618828834739732997651224933985665944286910828082790209390104617605901984481309436267250522895967218345006428218209025548630966455847733418193412922717615125237105718609042605562405246628573686147563462591151129199979026335225773980541686950489454110640379730507750736658063145896861920565272405563363979040390506538932713172834051830537549633391622897027877306052639443774693697880465292593038244593669750366045261441804122683172124858640181271962566688726097087997026227716646306638262021951179180579638821275782314542294928913694516155980342304599660555517248151837940984007380815884485264801123173085819707519438678490685180081943127778730807314727614974440478979721903511601083636247762158095406999011856824037485851895813868031227337691269116627940133851352218237680833268948174595944651978767937499056571898993564824039134968822735304336733478663588121669859229492385135759715870857660766139912947800137148923706133281011384599070170504803314956717058662008029047278586691997503704828553986888124278545657758528436670888598318475364257380911964004657027774195743113168473652774950388167267484176393858041095766678998589460027625004892962177307505811314376521492815607852287909009604229137730689979895274607848810442447905469042148766151569734733994643507637962319438429601833041773087803276854302711928218405733297874812835671970444977430429628296833862279749092877128921804117417401435083266066218427410226375991914764090288275146477399347471404412501509644683948944783817915277318738898726532832038316089749027240695595951247849214914997647805680175246694030598295836567547230015488736183397092894725746970903478138877090931225182589987727072698824138111400143404309039248554868407374460794487515611845021294118591629110485863856102992869439733399573893800972667580885781791957541494625670359829281190362916827401114236360132416493573745079172083540477179427404296364166393346663683200554323445138095003960377641143407433873924405469667510493265605383364876916933358940136310855077834620263727900745917921367072724442659358788943028852578532021841256999452997988155886308799993564459668876777232209308449945427436014142187510395463623218660504554658074403646015651984748937721788991307133816459872230601145337871 j.val
  caps := ![cap_relativeHlawka330Band1Box0520_0,cap_relativeHlawka330Band1Box0520_1,cap_relativeHlawka330Band1Box0520_2,cap_relativeHlawka330Band1Box0520_3,cap_relativeHlawka330Band1Box0520_4,cap_relativeHlawka330Band1Box0520_5,cap_relativeHlawka330Band1Box0520_6,cap_relativeHlawka330Band1Box0520_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0520_0 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3771493482204450406760046508721313096610105108509424569712492581193065740035045834898301474954547972596393475761744213215544721470116849531677035201697302044365003364589830884615028976705203477456879766919933224681470835857583637611842466318070016 (-436560185124683599369681/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0520_1 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3782748022642964900872156133214075893406055254274139277941735726961201240088041507543674680671560016630020546037963625065574016693795919240784111193587506564215790806211111746921929715717789590868671467319568883425010926303305187108963776386773248 (-87572584829149229055287/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0520_2 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3781960285297287051121258157683865937504474065792726969230931400424061649606982897814768719158285553099788129382551008411642276444583085703315717275875335798982990322406597130633997318586597536524914173055395317282479330380694591927641431815618689 (-54721467929753967562901/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0520_3 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3782915843021836010991056944732673496684241411664110197057844912313492790658908150998132067581462375307976021487415338333192011730488378800676060395941620578699874546943177467540907788395603137956453901770800453052765724180466239149242064112660738 (-437882357287785059533189/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0520_4 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3783311886613445202549776819212262467673314298297050006323496596269134701292742563935212206328847874402130307278434101921311724092617319487616813535762687095617043531361329938070289609040178864173049149708428976542277417663367540882414275135131779 (-437928199168418623603801/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0520_5 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3782503285675732796333480672232397147650811417516959689738514243697154526775572899659004704709249330337314149673825663050772519154792925524385151965606024404023406340878779934161457715300853676367422462491615365573762404184380128836673426626654467 (-87566921234069572216199/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0520_6 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3782450462498898011738816587485980068783143651551762164671768206144993007132706120756446909099711524001328474545319809203206659821842325291871969929309789059100505042346140511152666156932159997834664253503767854793656408970919727207986224864637187 (-87565699679329025326199/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0520_7 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3782146338528123349533073242836827562917345758512017560108647330185200381216992673296293619950220612626918171981412325336272049318606182779582067860215291825335221735281182183425114526604668391015568364860215581402286065251073975184166147579130115 (-437793293274874973308189/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0520_8 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3781463231705791905130817964779903288277601163146954375252207121078801298769713796247696432240134651662161598988787589109327616643741209670277676920074533675173201482291551204412576476867011109673849492983902392622766120808151893839319157094314113 (-218857111512579890565287/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0520_9 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3781954633113177396820394679492772602309688434253437216782573946024522921384297485390689909250619569367467781746428543509535080593248376127705221342115922683381507063805459748292694886233284689855408710439174257119246357951299499957199271663972613 (-218885546075339393836403/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0520_10 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3782841322751162329861561862246187251516369477082103464583183945670425338699930864973489268059521753051371406738862610083143106533209582186695924626338404708475829084855219698819329649368069582631339879318108448228813605082022228446012011143704839 (-437873732773542631187749/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0520_11 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3782868307372070999494477524340970189829510585553402436503078808193049158187094934559091902423490689102522969048939834997933577370294767147203390559320836528607407606629138095413296031879976674202602016455803075477129744260223450189988006171455751 (-218938427555119521798731/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0520_12 : ReplayLeaf 106 8 := (decodeReplayLeaf 16 3782303792228305401730045884771490131415459196158879255130174567105369200548768289413324174663392294083521977879882240451469107193275373586792670987549589696856948759374298019120826119766423678253401886956237635914999752377381969538758587371172103 (-437811516016427500464943/100500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0520 : ChartTree 106 8 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band1Box0520_0)
      (.leaf leaf_relativeHlawka330Band1Box0520_1))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0520_2)
        (.leaf leaf_relativeHlawka330Band1Box0520_3))
      (.split 0 true
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0520_4)
            (.leaf leaf_relativeHlawka330Band1Box0520_5))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0520_6)
            (.leaf leaf_relativeHlawka330Band1Box0520_7)))
        (.split 1 true
          (.split 2 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band1Box0520_8)
              (.leaf leaf_relativeHlawka330Band1Box0520_9))
            (.leaf leaf_relativeHlawka330Band1Box0520_10))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0520_11)
            (.leaf leaf_relativeHlawka330Band1Box0520_12)))))

private def supportIndex_relativeHlawka330Band1Box0520 {n : ℕ} (start : ℕ) (h : start+n≤106)
    (j : Fin n) : Fin 106 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0520_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0520.support (supportIndex_relativeHlawka330Band1Box0520 0 (by decide) j)).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0520_through106 : ∀ j : Fin 42, ((model_relativeHlawka330Band1Box0520.support (supportIndex_relativeHlawka330Band1Box0520 64 (by decide) j)).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0520 : ∀ j, ((model_relativeHlawka330Band1Box0520.support j).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0520 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0520_through64 a
    rwa [hEq] at hValid
  by_cases ht106 : j.val<106
  · let a : Fin 42 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0520 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0520_through106 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0520_0_valid : leaf_relativeHlawka330Band1Box0520_0.Valid model_relativeHlawka330Band1Box0520 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0520_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0520_1_valid : leaf_relativeHlawka330Band1Box0520_1.Valid model_relativeHlawka330Band1Box0520 (((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0520_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0520_2_valid : leaf_relativeHlawka330Band1Box0520_2.Valid model_relativeHlawka330Band1Box0520 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0520_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0520_3_valid : leaf_relativeHlawka330Band1Box0520_3.Valid model_relativeHlawka330Band1Box0520 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0520_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0520_4_valid : leaf_relativeHlawka330Band1Box0520_4.Valid model_relativeHlawka330Band1Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band1Box0520_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0520_5_valid : leaf_relativeHlawka330Band1Box0520_5.Valid model_relativeHlawka330Band1Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0520_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0520_6_valid : leaf_relativeHlawka330Band1Box0520_6.Valid model_relativeHlawka330Band1Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0520_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0520_7_valid : leaf_relativeHlawka330Band1Box0520_7.Valid model_relativeHlawka330Band1Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0520_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0520_8_valid : leaf_relativeHlawka330Band1Box0520_8.Valid model_relativeHlawka330Band1Box0520 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0520_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0520_9_valid : leaf_relativeHlawka330Band1Box0520_9.Valid model_relativeHlawka330Band1Box0520 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0520_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0520_10_valid : leaf_relativeHlawka330Band1Box0520_10.Valid model_relativeHlawka330Band1Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0520_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0520_11_valid : leaf_relativeHlawka330Band1Box0520_11.Valid model_relativeHlawka330Band1Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0520_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0520_12_valid : leaf_relativeHlawka330Band1Box0520_12.Valid model_relativeHlawka330Band1Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0520_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0520 : tree_relativeHlawka330Band1Box0520.Valid model_relativeHlawka330Band1Box0520 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0520_0_valid,leaf_relativeHlawka330Band1Box0520_1_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0520_2_valid,leaf_relativeHlawka330Band1Box0520_3_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0520_4_valid,leaf_relativeHlawka330Band1Box0520_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0520_6_valid,leaf_relativeHlawka330Band1Box0520_7_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0520_8_valid,leaf_relativeHlawka330Band1Box0520_9_valid⟩,leaf_relativeHlawka330Band1Box0520_10_valid⟩,⟨leaf_relativeHlawka330Band1Box0520_11_valid,leaf_relativeHlawka330Band1Box0520_12_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0520 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0520.orders model_relativeHlawka330Band1Box0520.signs := by
    simpa only [model_relativeHlawka330Band1Box0520,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0520.orders model_relativeHlawka330Band1Box0520.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0520.orders model_relativeHlawka330Band1Box0520.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0520.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0520_0_valid
    · exact cap_relativeHlawka330Band1Box0520_1_valid
    · exact cap_relativeHlawka330Band1Box0520_2_valid
    · exact cap_relativeHlawka330Band1Box0520_3_valid
    · exact cap_relativeHlawka330Band1Box0520_4_valid
    · exact cap_relativeHlawka330Band1Box0520_5_valid
    · exact cap_relativeHlawka330Band1Box0520_6_valid
    · exact cap_relativeHlawka330Band1Box0520_7_valid
  have hExtra : model_relativeHlawka330Band1Box0520.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0520.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0520,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0520.signs i (model_relativeHlawka330Band1Box0520.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0520 p (27/8 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n64,support_relativeHlawka330Band1Box0520,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0520 valid_relativeHlawka330Band1Box0520
private def model_relativeHlawka330Band1Box0521 : ChartReplay 64 41 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n64 (by decide) (271/191:ℚ) 66940935398258035211638538741059994638068877222110743738977061402065030756926597855746073351645804812380449864912828358460660957776248759648935667731791908707377245134643431175476358321804524295828667842159067321931272400707719405903547462373714263441958278165814291378010124932772970811253412421883888619704023126313876703101526657016859475007178576525024693181229216953945061776587544407204012610894638922645884326228062946130385466452274726401509933448087257602342761050221318774433123888697872647005722027308119355546185806456487253053431439573351712520310140800107635982540059237670813806497275432481200887047794039350892833256448677644776503432205223254029707608009801628847026838294650664360451624672666566493751266222871483871590037660744465796041340540043831863133613566986588483626012332579111003682741637089224084707433914717305636090390584099222310676108552371677572191174191759106173930630115123293518168410659312054830230628834456114526234744584603130232929286690829821318364720904896366255695619037342900440669130934496676940236047404043309379780 j.val
  caps := ![cap_relativeHlawka330Band1Box0520_0,cap_relativeHlawka330Band1Box0520_1,cap_relativeHlawka330Band1Box0520_2,cap_relativeHlawka330Band1Box0520_4,cap_relativeHlawka330Band1Box0520_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0521_0 : ReplayLeaf 41 5 := (decodeReplayLeaf 16 3783340225674784898679027281352827064701827943671182319959550819349988457805605265810171017266802774495196390687213522883968261055310462738933063437409872201868226991453179505578399349794765419071559468562238740256076541782198803817293937909379328 (-437931482363431334273227/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0521_1 : ReplayLeaf 41 5 := (decodeReplayLeaf 16 3781643059720028864408032942809338893234241388179202360925901945214953539248654195738887395046275659532772262623753889516709766897053786383766186523844900205578647818189506119606048223783732652074133187252928362328826866565795373063606163786379520 (-87547005545914433055287/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0521_2 : ReplayLeaf 41 5 := (decodeReplayLeaf 16 3781201876796341099930994233492530490502030875814333886558259314084860949451286363944699450582429418016455695771957711451885487468800807017957608260063702460462227417667472324114752001199519517341484138890962378403341892830866904170489882734964993 (-437683964034644065823227/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0521_3 : ReplayLeaf 41 5 := (decodeReplayLeaf 16 3782540845350780609589544630566206701268028896240972779372408771019863024652516911763981988225041398624486616613869776164993179265940928779588487643430205638286736089399648550647986177765946740147577139721716730099238022616972355751202552018317569 (-87567789518458878382787/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0521_4 : ReplayLeaf 41 5 := (decodeReplayLeaf 16 3780756760786014796374757890178820918648384688549714612699688817317356191727927107737445205579695412272393561793805956596152826639207907166797811483604987271774564757322701556512508699045031404189492124752124359841866125847552555082320664385077376 (-437632441733858132629981/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0521_5 : ReplayLeaf 41 5 := (decodeReplayLeaf 16 3783184907822975210853818539170936371112717211673700057731015843942355033125739691442366532693679013174011731782709077528681212666757186045198243103637230202699088279572430693718866653328903646703870738012031267850521588194048312382841487986471169 (-437913508248345931129981/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0521_6 : ReplayLeaf 41 5 := (decodeReplayLeaf 16 3780445786472287911434273611691529895888912385254181100313776450239742166707558324369487362975845900526239354097865584139432519069089094032153758647735865743818229844323973778687982118121124128709986101958827982952559073669988747175395420149964928 (-437596434791158627129981/100500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0521 : ChartTree 41 5 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band1Box0521_0)
      (.leaf leaf_relativeHlawka330Band1Box0521_1))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0521_2)
          (.leaf leaf_relativeHlawka330Band1Box0521_3))
        (.leaf leaf_relativeHlawka330Band1Box0521_4))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0521_5)
        (.leaf leaf_relativeHlawka330Band1Box0521_6)))

private theorem support_relativeHlawka330Band1Box0521 : ∀ j, ((model_relativeHlawka330Band1Box0521.support j).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0521_0_valid : leaf_relativeHlawka330Band1Box0521_0.Valid model_relativeHlawka330Band1Box0521 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0521) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0521_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0521_1_valid : leaf_relativeHlawka330Band1Box0521_1.Valid model_relativeHlawka330Band1Box0521 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0521) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0521_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0521_2_valid : leaf_relativeHlawka330Band1Box0521_2.Valid model_relativeHlawka330Band1Box0521 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0521) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0521_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0521_3_valid : leaf_relativeHlawka330Band1Box0521_3.Valid model_relativeHlawka330Band1Box0521 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0521) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0521_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0521_4_valid : leaf_relativeHlawka330Band1Box0521_4.Valid model_relativeHlawka330Band1Box0521 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0521) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0521_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0521_5_valid : leaf_relativeHlawka330Band1Box0521_5.Valid model_relativeHlawka330Band1Box0521 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0521) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0521_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0521_6_valid : leaf_relativeHlawka330Band1Box0521_6.Valid model_relativeHlawka330Band1Box0521 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0521) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0521_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0521 : tree_relativeHlawka330Band1Box0521.Valid model_relativeHlawka330Band1Box0521 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0521_0_valid,leaf_relativeHlawka330Band1Box0521_1_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0521_2_valid,leaf_relativeHlawka330Band1Box0521_3_valid⟩,leaf_relativeHlawka330Band1Box0521_4_valid⟩,⟨leaf_relativeHlawka330Band1Box0521_5_valid,leaf_relativeHlawka330Band1Box0521_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0521 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0521.orders model_relativeHlawka330Band1Box0521.signs := by
    simpa only [model_relativeHlawka330Band1Box0521,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0521.orders model_relativeHlawka330Band1Box0521.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0521.orders model_relativeHlawka330Band1Box0521.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0521.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0520_0_valid
    · exact cap_relativeHlawka330Band1Box0520_1_valid
    · exact cap_relativeHlawka330Band1Box0520_2_valid
    · exact cap_relativeHlawka330Band1Box0520_4_valid
    · exact cap_relativeHlawka330Band1Box0520_5_valid
  have hExtra : model_relativeHlawka330Band1Box0521.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0521.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0521,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0521.signs i (model_relativeHlawka330Band1Box0521.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0521 p (27/8 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n64,support_relativeHlawka330Band1Box0521,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0521 valid_relativeHlawka330Band1Box0521
private def cap_relativeHlawka330Band1Box0522_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(212203/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0522_5_valid : cap_relativeHlawka330Band1Box0522_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0522_5) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0522_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2494466658141/2500000000000:ℚ),(247859/12500000:ℚ),(20447/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0522_6_valid : cap_relativeHlawka330Band1Box0522_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0522_6) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(431583729/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0522_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9984993185833/10000000000000:ℚ),(310393/25000000:ℚ),(76649/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0522_7_valid : cap_relativeHlawka330Band1Box0522_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0522_7) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(2199172573/625000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(2199172573/625000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0522_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9987131945587/10000000000000:ℚ),(1241647/100000000:ℚ),(212069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0522_8_valid : cap_relativeHlawka330Band1Box0522_8.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0522_8) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(2199172573/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2199172573/625000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0522_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(995720333939/1000000000000:ℚ),(680983/25000000:ℚ),(19127/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0522_9_valid : cap_relativeHlawka330Band1Box0522_9.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0522_9) (p:=(27/8:ℚ)) (caps:=![⟨(2199172573/625000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(2199172573/625000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0522_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9975728435833/10000000000000:ℚ),(61961/3125000:ℚ),(76649/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0522_10_valid : cap_relativeHlawka330Band1Box0522_10.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0522_10) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(431583729/5000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0522_11 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9959336027027/10000000000000:ℚ),(10641/390625:ℚ),(211679/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0522_11_valid : cap_relativeHlawka330Band1Box0522_11.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0522_11) (p:=(27/8:ℚ)) (caps:=![⟨(2199172573/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2199172573/625000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0522 : ChartReplay 64 108 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n64 (by decide) (271/191:ℚ) 490109188224069100330073848515601446081999565791466313835175848974144357454765009536721713347858993823558231601390634918458989562805752387022984704387691201414603046908542013210248825651257735440225726797778083497115868314241039780763684753157858169019234160420779743098714886991194693218274348114501912466010557739006618286342019129176160807452253596057040859255052626198242732714288601664194881190343436302468638954241499527639482477272280458232635753859043088885148361445864297974671012946647836113625891442579071602491830182686538823738125182206802029205538316118370033148597396904483932502090505800343145693359686741879775817710950455030013393795302116928550341282919433141747018970751105264518466242144221456849987513182118989172501501851407881710923031395954988682386814113251788305970124235126138356205643591213158670012857920991953700138127228988122724900228871165248998119576222863403192345025375641138766618439275060846107803943687487893807299569895348405947729948601791166749839583873457444613736352166353966773380047065597139251970223271615933447440877398509943908564832841305656966646793678695357637639386165904850925793995073056835957172552064924603951701270200529353614666841385046237302277917845732701590945096531968862724378148133578785099974489933412633829618596422487274711702455596734980363247018976818545555264115804476022402207330352580176855791574192496195205170124360149003409511851521251738543150474780588255954352195530399512078693582599524949937202753490280036698744522847446631440879501087685557488090157043030234171032696186043586472966567190528572971904272590506065023650420665669365566018613313127336919267628852968282625096500826559758519762056949401154949106865438867425149997312872631887596898764301932104426260198863410468782616546251865159955158984053923885935995560204571497893336300820417241478646463104752256354806932117341430143220040309220305322272192499401514219654111657158079327206652270673256998429586035772831722869717094717408394905165517647856576032459344605970520132246161649514912590630821879943694704800055665496770547578194839359061291172187711736290309614059594900469522646593923490733451600090832576054354720780549652872320626629855398159535937969767002042490203751187537551615109745613089863558910163010231051237751358077686529457062133178110301666305684547942245239630875237403815514263172961110919378011404071277189012504639768971543277470278432537687047580267202138414763511662233569832925030668130574235090358352193711337598374008877594536943843100486160931694431998544657809249788394515829484543316190643271861789914210219868114379501817105701997456256603729688419722353474848067473944541394035172649589364882349493195181531918874429639107065646131185026249180454667927990753755841697031904402327778233900053148841700205222110715263256 j.val
  caps := ![cap_relativeHlawka330Band1Box0520_1,cap_relativeHlawka330Band1Box0520_3,cap_relativeHlawka330Band1Box0520_0,cap_relativeHlawka330Band1Box0520_7,cap_relativeHlawka330Band1Box0520_4,cap_relativeHlawka330Band1Box0522_5,cap_relativeHlawka330Band1Box0522_6,cap_relativeHlawka330Band1Box0522_7,cap_relativeHlawka330Band1Box0522_8,cap_relativeHlawka330Band1Box0522_9,cap_relativeHlawka330Band1Box0522_10,cap_relativeHlawka330Band1Box0522_11,cap_relativeHlawka330Band1Box0520_5,cap_relativeHlawka330Band1Box0520_2,cap_relativeHlawka330Band1Box0520_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0522_0 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3782924855260092961361027471830971764331101204799335086089271216831730230747519468804995896711693388980483265916817996494464780679670232573239581083778497945087162853248323078627072969927987248456092673187887877869603895263902290337956085511614593 (-437883394541042078419681/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_1 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3781370374395428273265333786749689619861895493184402313372699064823019071934139495042306588767066680164145873384791973821479105055861414173256055836359650596693643625174323768541550240190057655208291124478201127812601066504600801336699645504168065 (-87540692920447480545287/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_2 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3783111846180459107477875777727816750246036171793593066633321195743369261737263518618241206896086191891440166661332523333364728883343102505982680224079841961099297519121899079373247724069130329749826248598009325102920374170151341359684367565664516 (-27369065607031038059743/6281250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_3 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3774934933012826101215551196165410649366704936571985085997354835204970983320844898060593209995062996544334398054662058200460931212975650375807181557406258834176606251764515021387940970502426183553266827364276842434372663231866652530372976112513284 (-17478341946572823795847/4020000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_4 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3783469835205323900467476347999694943047836890421647077474736767421695977181355064391531457925857465909709215399443154698215255884828833261233869015124537867686804703287584621798358653752745635099362383798258292655617200577590893604628818944131203 (-109486620248554629896713/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_5 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3782989269321391930477950454391132104872386003686990645047227142696499082653218772877375197571000516549820956592761056110174751609252291833763777223218521859470767849737851850471881677494166621249155557793345387772693838946564792663399432975757575 (-437890856539328595349021/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_6 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3782677201036546854873020706372107828506426736638731602971402609288036281105486222716593839328052814463638697117722695336643300837050294229696757742194071993329643068981451542499333384514161946174405007988635796257813662102576809017721567191003264 (-218927372147678348395889/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_7 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3782369039791408813105122121386220018361736541778893980992206838110971412892848973552547953348582347068256317794786964589369583170225636706148935344510194445206090359022661817000593897388361262962112844595620872886636610531268713825488977310200074 (-437819066679769231994461/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_8 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3778164309705919129118010701821952610338000378129630397875236362412513371432710436677455701249278481626048730697062607307098244861098258501226700425295025060342744216962978398577978270145571123897125330438632084627635354211363956642575614461030660 (-437332354339348678270861/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_9 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3782423972769685454514911938708221804185850486206110777225044700910480744622766632325766515407278867794294318475668013621919608463270099183283646503061376694070252368580238923808291879027420664076119531458919625098765931882345337346903896764895362 (-437825422528877446306309/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_10 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3783108564267104870696977920753379095069147527422374695730711545137579001376964091575407354806411777644929565238266637414611818398942738203989684032601406610666267916718239407737325209666062390680120050107691817320633776141748386358723580686033026 (-87580931853108533356199/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_11 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3782212836343932031420614979324037272380264400325617679612246391456978129809729175404601020396787290725272485199752840688849715501410962723068501353295427267454618827389118332914817152773440418162749633164753046581199841663037589308568969460265229 (-54725122097078726662901/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_12 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3781921918167366445851559824259565022537745146063597937861618602379825438582229888339431731783544102175939519146893954690809262745660310730566523405345574471719764446798569605308754586533031467066890529668326237871994000295091222278702131328790788 (-437767306682942717803801/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_13 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3782738489466080146044212348061526534500685448753955279837913798534559644802831909362881596038329993829880686394039266239387064071848991595182489520711243556477365395984391260501323428696701110302459930080426575544970379201359691859276615862661380 (-218930917006521522481757/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_14 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3783093977985533003753724225857020972220067831004843410775212311799617175994964513746820188270544448157695830879055856957228522161878073608618132619985791162469228538493387306167621881701831082640928252367207659095191543713510329848701742500540546 (-437902977885497607920689/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0522_15 : ReplayLeaf 108 15 := (decodeReplayLeaf 16 3783456629411115248094769421325316543539578782736929617359179037054109664349038664908371197447182708440486472419420317820961923853475751207887544382698035459340493158888523034424872174853205229189864255589172989047750792786978461449204446652739853 (-437944957100832741339943/100500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0522 : ChartTree 108 15 :=
  .split 0 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band1Box0522_0)
      (.leaf leaf_relativeHlawka330Band1Box0522_1))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0522_2)
              (.leaf leaf_relativeHlawka330Band1Box0522_3))
            (.split 2 false
              (.split 0 true
                (.leaf leaf_relativeHlawka330Band1Box0522_4)
                (.split 1 false
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0522_5)
                    (.leaf leaf_relativeHlawka330Band1Box0522_6))
                  (.leaf leaf_relativeHlawka330Band1Box0522_7)))
              (.leaf leaf_relativeHlawka330Band1Box0522_8)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0522_9)
            (.leaf leaf_relativeHlawka330Band1Box0522_10)))
        (.leaf leaf_relativeHlawka330Band1Box0522_11))
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0522_12)
            (.leaf leaf_relativeHlawka330Band1Box0522_13))
          (.leaf leaf_relativeHlawka330Band1Box0522_14))
        (.leaf leaf_relativeHlawka330Band1Box0522_15)))

private def supportIndex_relativeHlawka330Band1Box0522 {n : ℕ} (start : ℕ) (h : start+n≤108)
    (j : Fin n) : Fin 108 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0522_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0522.support (supportIndex_relativeHlawka330Band1Box0522 0 (by decide) j)).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0522_through108 : ∀ j : Fin 44, ((model_relativeHlawka330Band1Box0522.support (supportIndex_relativeHlawka330Band1Box0522 64 (by decide) j)).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0522 : ∀ j, ((model_relativeHlawka330Band1Box0522.support j).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0522 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0522_through64 a
    rwa [hEq] at hValid
  by_cases ht108 : j.val<108
  · let a : Fin 44 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0522 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0522_through108 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0522_0_valid : leaf_relativeHlawka330Band1Box0522_0.Valid model_relativeHlawka330Band1Box0522 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0522_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_1_valid : leaf_relativeHlawka330Band1Box0522_1.Valid model_relativeHlawka330Band1Box0522 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0522_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_2_valid : leaf_relativeHlawka330Band1Box0522_2.Valid model_relativeHlawka330Band1Box0522 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0522_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_3_valid : leaf_relativeHlawka330Band1Box0522_3.Valid model_relativeHlawka330Band1Box0522 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0522_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_4_valid : leaf_relativeHlawka330Band1Box0522_4.Valid model_relativeHlawka330Band1Box0522 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0522_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_5_valid : leaf_relativeHlawka330Band1Box0522_5.Valid model_relativeHlawka330Band1Box0522 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0522_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_6_valid : leaf_relativeHlawka330Band1Box0522_6.Valid model_relativeHlawka330Band1Box0522 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0522_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_7_valid : leaf_relativeHlawka330Band1Box0522_7.Valid model_relativeHlawka330Band1Box0522 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0522_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_8_valid : leaf_relativeHlawka330Band1Box0522_8.Valid model_relativeHlawka330Band1Box0522 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0522_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_9_valid : leaf_relativeHlawka330Band1Box0522_9.Valid model_relativeHlawka330Band1Box0522 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0522_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_10_valid : leaf_relativeHlawka330Band1Box0522_10.Valid model_relativeHlawka330Band1Box0522 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0522_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_11_valid : leaf_relativeHlawka330Band1Box0522_11.Valid model_relativeHlawka330Band1Box0522 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0522_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_12_valid : leaf_relativeHlawka330Band1Box0522_12.Valid model_relativeHlawka330Band1Box0522 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0522_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_13_valid : leaf_relativeHlawka330Band1Box0522_13.Valid model_relativeHlawka330Band1Box0522 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0522_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_14_valid : leaf_relativeHlawka330Band1Box0522_14.Valid model_relativeHlawka330Band1Box0522 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0522_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0522_15_valid : leaf_relativeHlawka330Band1Box0522_15.Valid model_relativeHlawka330Band1Box0522 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0522) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0522_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0522 : tree_relativeHlawka330Band1Box0522.Valid model_relativeHlawka330Band1Box0522 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0522_0_valid,leaf_relativeHlawka330Band1Box0522_1_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0522_2_valid,leaf_relativeHlawka330Band1Box0522_3_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0522_4_valid,⟨⟨leaf_relativeHlawka330Band1Box0522_5_valid,leaf_relativeHlawka330Band1Box0522_6_valid⟩,leaf_relativeHlawka330Band1Box0522_7_valid⟩⟩,leaf_relativeHlawka330Band1Box0522_8_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0522_9_valid,leaf_relativeHlawka330Band1Box0522_10_valid⟩⟩,leaf_relativeHlawka330Band1Box0522_11_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0522_12_valid,leaf_relativeHlawka330Band1Box0522_13_valid⟩,leaf_relativeHlawka330Band1Box0522_14_valid⟩,leaf_relativeHlawka330Band1Box0522_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0522 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0522.orders model_relativeHlawka330Band1Box0522.signs := by
    simpa only [model_relativeHlawka330Band1Box0522,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0522.orders model_relativeHlawka330Band1Box0522.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0522.orders model_relativeHlawka330Band1Box0522.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0522.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0520_1_valid
    · exact cap_relativeHlawka330Band1Box0520_3_valid
    · exact cap_relativeHlawka330Band1Box0520_0_valid
    · exact cap_relativeHlawka330Band1Box0520_7_valid
    · exact cap_relativeHlawka330Band1Box0520_4_valid
    · exact cap_relativeHlawka330Band1Box0522_5_valid
    · exact cap_relativeHlawka330Band1Box0522_6_valid
    · exact cap_relativeHlawka330Band1Box0522_7_valid
    · exact cap_relativeHlawka330Band1Box0522_8_valid
    · exact cap_relativeHlawka330Band1Box0522_9_valid
    · exact cap_relativeHlawka330Band1Box0522_10_valid
    · exact cap_relativeHlawka330Band1Box0522_11_valid
    · exact cap_relativeHlawka330Band1Box0520_5_valid
    · exact cap_relativeHlawka330Band1Box0520_2_valid
    · exact cap_relativeHlawka330Band1Box0520_6_valid
  have hExtra : model_relativeHlawka330Band1Box0522.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0522.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0522,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0522.signs i (model_relativeHlawka330Band1Box0522.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0522 p (27/8 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n64,support_relativeHlawka330Band1Box0522,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0522 valid_relativeHlawka330Band1Box0522
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (27/8 : ℝ)≤p) (hb : p≤(271/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0520 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0521 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0522 p ha hb X h he ht

#print axioms solution
