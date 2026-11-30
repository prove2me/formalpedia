-- Prove2me | solution 1 for Hlawka330.b1r54
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:49:37.669142+00:00
-- url     : https://prove2.me/submissions/7e35aaf2-52a8-43bf-92e6-7efcd4833e5a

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
private def cap_relativeHlawka330Band1Box0540_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(212203/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0540_0_valid : cap_relativeHlawka330Band1Box0540_0.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0540_0) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0540_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(212069/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0540_1_valid : cap_relativeHlawka330Band1Box0540_1.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0540_1) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0540_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(212203/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0540_2_valid : cap_relativeHlawka330Band1Box0540_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0540_2) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0540_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(247859/12500000:ℚ),(212069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0540_3_valid : cap_relativeHlawka330Band1Box0540_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0540_3) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0540_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0540_4_valid : cap_relativeHlawka330Band1Box0540_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0540_4) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0540_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(247859/12500000:ℚ),(1096849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0540_5_valid : cap_relativeHlawka330Band1Box0540_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0540_5) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0540_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0540_6_valid : cap_relativeHlawka330Band1Box0540_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0540_6) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0540_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(1096849/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0540_7_valid : cap_relativeHlawka330Band1Box0540_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0540_7) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0540_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9955762673881/10000000000000:ℚ),(1981629/100000000:ℚ),(1981629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0540_8_valid : cap_relativeHlawka330Band1Box0540_8.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0540_8) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0540 : ChartReplay 64 130 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n64 (by decide) (271/191:ℚ) 91261435121417485600068525871785015919318547179392349928893238086962366377006426925330172199960573627343164820160929734005281782467253109826061466491108520097150393127661987873700874907939194808861659000413704505959602808480751942903120756940265222525774893863605732454571488979418325717769452936450249317971182452417548360126190018844877929568656938616176545564878432730091545242375637532775793023341062462344311366846584198040734875890626633826260843775730013975104333517609102338323903471611847937538353726043950294236076127039125238794469025469353190614245568754307620311068678202197652971660216796743232325506520989992557281679376991775854310342057777507830569368180943318101612972374851569787254073963106957498908168776333435942995893030823797841683169335875768621091055285029133983057493256916872535948259956425214845630591494126341406955250074471227293514457135121696287884227865674253488964809240422453282989872014137600710016011531969672572732751236365323065338589283857326759067530745853435212905297529830042128756177262633286068930961667307358613885750068176662388129153079875684204895138778314129061816907966208816785750775351953311781541027463452669828412145710096385664828600669395163671429594440401963357498989370893445110485027043083782669328129361098577850956486525967636105107409826067774210511737928391955399509140182891093659725462291029866231387519430580138980437172672457208595305217626162793226474350389858926829428287832914880433834532845650392028755676458256064627120235442567818893514932058488144787377983252104706597538565640828158192320513643954509837725111876258106086349275413844356742689420014040714274153188539861467750689285645882245810478532804518926031554267447914298767063590298114177156348825938548922678192040346746928632836779363742159228769029866449949202447550287514487940055570067903727166284224322737246642405308977846965329089117761807111474904529988751477736336011067763107303480500150299777843599167031717988279412830345722671054012628212103757032358610001470487681784748369389215478496498124962053755001020842624787019720886949655273896942384120377977673752021946132222898967776201762852087115010368134446737799555735027105286359584341448852402409406623152116940052709996265259161412112812537153553138955483477749670567274127727177406051359429418489173747861365391418746333096272527610293904472805795659888823590369247085351844258727407376116794967168184884844850544660000346417955470084968139958160179846493999650917818155761736739234592724064364938617462121351181316650910154653872555180962321513359934879561547492157393310013050623141995217690652406045693577641564598580643637902235480388578519092409155408066891276309589983777412652846197627760178869085500162432797168940867961249901957118585948852007346817655729124762301232253703198399504678896723204172061835727139474654047504085850505797016784345655103012295844572923278177618481090807895492397266662282542382945327050975687503011127467854283793037930589406266543173229511824678732316770604621661500932521280603106159367982575910119962137375774959692178786059298768894908160345142973151629146675963849244714020386866299695785827612264697133901053128958257286716777185809114516475967668863010675397686831392816207540496346887487786298988216286274946004043111322190568740040706011069138659276982083472553487627727300344857222417823895334421876874368101386403971 j.val
  caps := ![cap_relativeHlawka330Band1Box0540_0,cap_relativeHlawka330Band1Box0540_1,cap_relativeHlawka330Band1Box0540_2,cap_relativeHlawka330Band1Box0540_3,cap_relativeHlawka330Band1Box0540_4,cap_relativeHlawka330Band1Box0540_5,cap_relativeHlawka330Band1Box0540_6,cap_relativeHlawka330Band1Box0540_7,cap_relativeHlawka330Band1Box0540_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0540_0 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3781958592246747210252100938528261384834858308136363721654409021485564286269425163918969959957619082963826383162749957193363552961825655945059324480045452515448283689877175635129347636375200436859967579230996067104337771804790620386854306978369665 (-437771552826697489646803/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_1 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3781812911759547501015390012925200064059577378843478238599823876225123078781625287986447196059302505440970381854669164940299600832608353985133014298508125795691604595744325283842154170021247757517192862005789384832999845714661298857963275974635649 (-437754690704121500671489/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_2 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3783495048634898157540056585900454796907882548849620193885720554392290445729716110015260900206003656114517343729107544904011863445479970771619051072029599159566129147513767800033961284400738796611642612061008024962959669040360503324458037099704449 (-218974699284829220281757/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_3 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3783286334573763533889035249181893497596483866987636551317115240905457116935690235085245325740918113173308008497808692395652384932771581351554894760722761159693620795217650938068628714175777170468645725204782961132512678040058741605515370375053441 (-437925237830832335236741/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_4 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3783366428887751571360780352417975676466278766651922305630600059304092556721135458104217434654996880523330215903211394206072754604312909338516094827214007773730370363029341174019493201324833366154672738405516876822806558146560869829313988682641537 (-437934509761163925923227/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_5 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3783192044682173592178754295407132039593518012322810066244954506155948577927283157499009547134495709960505829268477144186233868417526115303345509003041441757500881333823692184866238453848647764523370408961882343077750226084707653562154823999766657 (-437914328453563973273227/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_6 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3761708431493513261080114076363408169701916866243173612894740829817771677223032478570362083798014318193804196989157196702452344915090766695228565720946289666978787874307986730294164393779882738706125022324751052168658277988112627930896146858070145 (-435427551339011555666473/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_7 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3782651675043796176527413701309754240005355063529995697470847918770510085415360710972732539624118540990409286398309280300704752937939308725706831942243610224621193936444974070701034634497533195609336672654452181690870086069018904943427466921718019 (-437851780840437460171489/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_8 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3781512408312234288263018258795030393795104084949393356791650229118873805870468255277054794424807450351383911315001322987646326526037692753809605858761663340250284772521246918518099184013061764382151809071222387499305839532101325110651678109413635 (-17508796086741732093847/4020000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_9 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3782131882481207664396667890689816543573884255428960641452430004801491214309732973676988631541729537311000511932234705911392065132617125380099542426936286925810025412962041547760549187542514090426934853031972597396684145968071961457350080627945731 (-17511664438578324117847/4020000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_10 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3780883192590925759544563442420663623624401729173049671415009693167206367358396045661380231323477935820114271479007572244482432654053741501333060814359467330657377221896018570762622211313724799871402913699114800710751390404118788452206626087579907 (-218823534401537904090287/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_11 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3782402015206533706283066516347566081357225843463340932442038112804241255307424567847332696830257691093833513757536522019353840625486724941261617939111836621549656705598940785782867799914229751661592627493927246203799751773779083139955708732584200 (-218911438288963538041541/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_12 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3781243760261997087557335174756590393375422766871317152092341766391854103651249527860981442465309271651163493272583394855944680989027957279035856120440096397406638064877871025722398169745873776861933310586797170693576186544283800579268716277477640 (-437688808536154832173369/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_13 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3782221588112875158722362848839400676926715685734230485916261932046357816313207997632623916947936354505617584828699644452418097559511586783656462767830037493236320705140383681449210276191001869431150567441659371579432958523608309935200253905416456 (-437801992125536547073369/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_14 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3780968965135954654901644232977246629815530697741639498999414303299980648460062129169626311698019042827582787116186076670109694414359131475789814078952913429338616731970196014272066682009764022501594334238540727429193923154413825056131094142202120 (-87531399757500971529611/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_15 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3783370830819155140461310549045569855466755806466570944098989941940468065990520004841884016373747346952773659744873980820720622892730012031717780758200935082050119376338846601833306707218598659089921809126598153473177504193147668567691038748520707 (-437935029910326417335869/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_16 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3782752164105053898071011989047148171003769337442027498879255842704990952271987251364002145160968829099066646489047930419393899778359030424562157866650313542371041766847560677394916658953327334174312616939119096740833972255638957739839542475043075 (-437863411041395203190287/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_17 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3783040894339383883383381749536186123486394464608124044963151630410096079725888971807477678288045770141048314592523615625443024098909441806359969287847581761316613934608949443455909164166533887061646730026705659109552026370713010122954713591132424 (-437896829887448864563063/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_18 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3782754352047289574901997903495585784789840710754052859322652343237128245041510736903809136410033887305263950837942596543420985804166472945772322204773184014964342683984694932528166765805003458242365346435407896689281874783270745309719954114162952 (-437863672302178590832519/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0540_19 : ReplayLeaf 130 9 := (decodeReplayLeaf 16 3781166713438980354338051922700815576288392227125167309628931761778994917298473989601854675326532490618101101013867492131181721457433442139061682791155939327936910948429731677904763867389015555001877852089748124308071276174494857034463404619149573 (-218839949306108344004981/50250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0540 : ChartTree 130 9 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band1Box0540_0)
              (.leaf leaf_relativeHlawka330Band1Box0540_1))
            (.leaf leaf_relativeHlawka330Band1Box0540_2))
          (.leaf leaf_relativeHlawka330Band1Box0540_3))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band1Box0540_4)
          (.leaf leaf_relativeHlawka330Band1Box0540_5)))
      (.leaf leaf_relativeHlawka330Band1Box0540_6))
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0540_7)
              (.leaf leaf_relativeHlawka330Band1Box0540_8))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0540_9)
              (.leaf leaf_relativeHlawka330Band1Box0540_10)))
          (.split 2 false
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0540_11)
              (.leaf leaf_relativeHlawka330Band1Box0540_12))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0540_13)
              (.leaf leaf_relativeHlawka330Band1Box0540_14))))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0540_15)
            (.leaf leaf_relativeHlawka330Band1Box0540_16))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0540_17)
            (.leaf leaf_relativeHlawka330Band1Box0540_18))))
      (.leaf leaf_relativeHlawka330Band1Box0540_19))

private def supportIndex_relativeHlawka330Band1Box0540 {n : ℕ} (start : ℕ) (h : start+n≤130)
    (j : Fin n) : Fin 130 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0540_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0540.support (supportIndex_relativeHlawka330Band1Box0540 0 (by decide) j)).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0540_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0540.support (supportIndex_relativeHlawka330Band1Box0540 64 (by decide) j)).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0540_through130 : ∀ j : Fin 2, ((model_relativeHlawka330Band1Box0540.support (supportIndex_relativeHlawka330Band1Box0540 128 (by decide) j)).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0540 : ∀ j, ((model_relativeHlawka330Band1Box0540.support j).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0540 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0540_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0540 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0540_through128 a
    rwa [hEq] at hValid
  by_cases ht130 : j.val<130
  · let a : Fin 2 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0540 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0540_through130 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0540_0_valid : leaf_relativeHlawka330Band1Box0540_0.Valid model_relativeHlawka330Band1Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0540_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_1_valid : leaf_relativeHlawka330Band1Box0540_1.Valid model_relativeHlawka330Band1Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0540_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_2_valid : leaf_relativeHlawka330Band1Box0540_2.Valid model_relativeHlawka330Band1Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0540_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_3_valid : leaf_relativeHlawka330Band1Box0540_3.Valid model_relativeHlawka330Band1Box0540 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0540_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_4_valid : leaf_relativeHlawka330Band1Box0540_4.Valid model_relativeHlawka330Band1Box0540 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0540_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_5_valid : leaf_relativeHlawka330Band1Box0540_5.Valid model_relativeHlawka330Band1Box0540 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0540_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_6_valid : leaf_relativeHlawka330Band1Box0540_6.Valid model_relativeHlawka330Band1Box0540 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0540_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_7_valid : leaf_relativeHlawka330Band1Box0540_7.Valid model_relativeHlawka330Band1Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0540_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_8_valid : leaf_relativeHlawka330Band1Box0540_8.Valid model_relativeHlawka330Band1Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0540_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_9_valid : leaf_relativeHlawka330Band1Box0540_9.Valid model_relativeHlawka330Band1Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0540_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_10_valid : leaf_relativeHlawka330Band1Box0540_10.Valid model_relativeHlawka330Band1Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0540_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_11_valid : leaf_relativeHlawka330Band1Box0540_11.Valid model_relativeHlawka330Band1Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0540_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_12_valid : leaf_relativeHlawka330Band1Box0540_12.Valid model_relativeHlawka330Band1Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0540_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_13_valid : leaf_relativeHlawka330Band1Box0540_13.Valid model_relativeHlawka330Band1Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0540_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_14_valid : leaf_relativeHlawka330Band1Box0540_14.Valid model_relativeHlawka330Band1Box0540 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0540_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_15_valid : leaf_relativeHlawka330Band1Box0540_15.Valid model_relativeHlawka330Band1Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0540_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_16_valid : leaf_relativeHlawka330Band1Box0540_16.Valid model_relativeHlawka330Band1Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0540_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_17_valid : leaf_relativeHlawka330Band1Box0540_17.Valid model_relativeHlawka330Band1Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0540_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_18_valid : leaf_relativeHlawka330Band1Box0540_18.Valid model_relativeHlawka330Band1Box0540 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0540_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0540_19_valid : leaf_relativeHlawka330Band1Box0540_19.Valid model_relativeHlawka330Band1Box0540 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0540) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0540_19 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0540 : tree_relativeHlawka330Band1Box0540.Valid model_relativeHlawka330Band1Box0540 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0540_0_valid,leaf_relativeHlawka330Band1Box0540_1_valid⟩,leaf_relativeHlawka330Band1Box0540_2_valid⟩,leaf_relativeHlawka330Band1Box0540_3_valid⟩,⟨leaf_relativeHlawka330Band1Box0540_4_valid,leaf_relativeHlawka330Band1Box0540_5_valid⟩⟩,leaf_relativeHlawka330Band1Box0540_6_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0540_7_valid,leaf_relativeHlawka330Band1Box0540_8_valid⟩,⟨leaf_relativeHlawka330Band1Box0540_9_valid,leaf_relativeHlawka330Band1Box0540_10_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0540_11_valid,leaf_relativeHlawka330Band1Box0540_12_valid⟩,⟨leaf_relativeHlawka330Band1Box0540_13_valid,leaf_relativeHlawka330Band1Box0540_14_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0540_15_valid,leaf_relativeHlawka330Band1Box0540_16_valid⟩,⟨leaf_relativeHlawka330Band1Box0540_17_valid,leaf_relativeHlawka330Band1Box0540_18_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0540_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0540 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0540.orders model_relativeHlawka330Band1Box0540.signs := by
    simpa only [model_relativeHlawka330Band1Box0540,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0540.orders model_relativeHlawka330Band1Box0540.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0540.orders model_relativeHlawka330Band1Box0540.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0540.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0540_0_valid
    · exact cap_relativeHlawka330Band1Box0540_1_valid
    · exact cap_relativeHlawka330Band1Box0540_2_valid
    · exact cap_relativeHlawka330Band1Box0540_3_valid
    · exact cap_relativeHlawka330Band1Box0540_4_valid
    · exact cap_relativeHlawka330Band1Box0540_5_valid
    · exact cap_relativeHlawka330Band1Box0540_6_valid
    · exact cap_relativeHlawka330Band1Box0540_7_valid
    · exact cap_relativeHlawka330Band1Box0540_8_valid
  have hExtra : model_relativeHlawka330Band1Box0540.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0540.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0540,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0540.signs i (model_relativeHlawka330Band1Box0540.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0540 p (27/8 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n64,support_relativeHlawka330Band1Box0540,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0540 valid_relativeHlawka330Band1Box0540
private def model_relativeHlawka330Band1Box0541 : ChartReplay 64 52 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n64 (by decide) (271/191:ℚ) 88513527551680206769225823456672715110521859165904941800019186995506349507825805421306487732281782604349691958151791581428608639540636405343870258523724619346388472210724103984950765041042302171668158098911316071027850636467301914103723463260226935793426525415856581065689734907928097936426452182089003900075047192855315392015013310453579129969182273277148739772415295835431001539300296469287357928301764003107891225145160237612880133873134125897420004233812633972399571283840610160918501913782134179768301996465138992371987497064495352654317028820222813790333814201228563950998006083579235417373653647736620623293444029779863956738115158664992004128006010741825910335964588829150822209176851745983056397688579256453368851892913552400191920549569636086081952542707589580519832018097202933469158223351015927744436196214052721759965143887000103841719954527709124517191928801707576758115691333677829173355696580721793274057033735265521100401579904665433800619240271843222390743406134911910554993324170444716967116883551576866275041917021675338394393112667213563605034611991731804655244897283391146723044314116554182445303929860853364519521144992472632903520130233703390230324068337496148044399738643547368303176831987573402990533741472788865187341535187616818388428248221147414179743310228300418130386492535705282761835536814429354982418945486557043 j.val
  caps := ![cap_relativeHlawka330Band1Box0540_4,cap_relativeHlawka330Band1Box0540_2,cap_relativeHlawka330Band1Box0540_7,cap_relativeHlawka330Band1Box0540_3,cap_relativeHlawka330Band1Box0540_8,cap_relativeHlawka330Band1Box0540_5,cap_relativeHlawka330Band1Box0540_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0541_0 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3783203739754361760898792314464703524824342422214535957462412396360944836336986184399958971432280994408157567282621198770643360701054928593470759246432703786673172237057685284138359825028254501189263190197849544006975433865611503315703175467970816 (-218957840105861040273227/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0541_1 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3775969256657864408112675995897185244532730185862499324067631053222097239067006724235202291756741298124164573422910623682423236695295843510554720345831335737884426413096192212272430094578433913871116005919431284315573214375235439386056624868126850 (-87415653561674111985287/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0541_2 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3782207444629137297540541271905036071134400288040292372048413425263718225049456237338159097666467029675418714201720688206194597722858253308723765625310520421116710280544877300739897659246647682153916761497555216098484398042740783026240525065203969 (-437800358785258546036741/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0541_3 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3783270576180279152700802741680015106437708487768789858970271098235998234140702797506133578967993253418617551768748906321262477557700498385845975659459771831762526200898649691300401073068914830162246551500790107167054136101279335057105318254686465 (-87584683838871800302787/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0541_4 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3782259460351099609805049302554786494671215402910421684033215242944513875823384272958560779764147874883583753237887776816695339533000920951015558828681849676312331783333990648141863782829548654659609635667030358667570464578549186577317536383291520 (-218903190778322403704981/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0541_5 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3782653368094335469323352735565107945001983455708329655620460898073903093266411658011698365486690216411103759331439610650819462929326856410064569534520237462656006740320248235349700167209074403857726565294806933812284057609674452949451975647768838 (-87570394327751798415287/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0541_6 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3783180063093739125202817565306853685440197778993440844809010148282176822744955165637408113526461795887308699277708844662943272535591328356576490259602163839195584900381994871836940312044295353319241816979543961795808498573664230172781098814615809 (-437912935885463639123227/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0541_7 : ReplayLeaf 52 7 := (decodeReplayLeaf 16 3780566487952295474052414596424611270540075919316358936268471014020662872231100864428446266740762009966879191923625388276432313804753552637282329995693294200344391347591964613162083923305030819703505697062706697724482449504707143037373117933179008 (-437610416341068758289943/100500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0541 : ChartTree 52 7 :=
  .split 1 true
    (.split 2 false
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band1Box0541_0)
        (.leaf leaf_relativeHlawka330Band1Box0541_1))
      (.split 0 false
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0541_2)
          (.leaf leaf_relativeHlawka330Band1Box0541_3))
        (.leaf leaf_relativeHlawka330Band1Box0541_4)))
    (.split 2 true
      (.leaf leaf_relativeHlawka330Band1Box0541_5)
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0541_6)
        (.leaf leaf_relativeHlawka330Band1Box0541_7)))

private theorem support_relativeHlawka330Band1Box0541 : ∀ j, ((model_relativeHlawka330Band1Box0541.support j).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0541_0_valid : leaf_relativeHlawka330Band1Box0541_0.Valid model_relativeHlawka330Band1Box0541 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0541) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0541_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0541_1_valid : leaf_relativeHlawka330Band1Box0541_1.Valid model_relativeHlawka330Band1Box0541 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0541) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0541_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0541_2_valid : leaf_relativeHlawka330Band1Box0541_2.Valid model_relativeHlawka330Band1Box0541 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0541) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0541_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0541_3_valid : leaf_relativeHlawka330Band1Box0541_3.Valid model_relativeHlawka330Band1Box0541 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0541) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0541_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0541_4_valid : leaf_relativeHlawka330Band1Box0541_4.Valid model_relativeHlawka330Band1Box0541 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0541) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0541_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0541_5_valid : leaf_relativeHlawka330Band1Box0541_5.Valid model_relativeHlawka330Band1Box0541 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0541) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0541_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0541_6_valid : leaf_relativeHlawka330Band1Box0541_6.Valid model_relativeHlawka330Band1Box0541 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0541) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0541_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0541_7_valid : leaf_relativeHlawka330Band1Box0541_7.Valid model_relativeHlawka330Band1Box0541 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0541) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0541_7 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0541 : tree_relativeHlawka330Band1Box0541.Valid model_relativeHlawka330Band1Box0541 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band1Box0541_0_valid,leaf_relativeHlawka330Band1Box0541_1_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0541_2_valid,leaf_relativeHlawka330Band1Box0541_3_valid⟩,leaf_relativeHlawka330Band1Box0541_4_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0541_5_valid,⟨leaf_relativeHlawka330Band1Box0541_6_valid,leaf_relativeHlawka330Band1Box0541_7_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0541 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0541.orders model_relativeHlawka330Band1Box0541.signs := by
    simpa only [model_relativeHlawka330Band1Box0541,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0541.orders model_relativeHlawka330Band1Box0541.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0541.orders model_relativeHlawka330Band1Box0541.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0541.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0540_4_valid
    · exact cap_relativeHlawka330Band1Box0540_2_valid
    · exact cap_relativeHlawka330Band1Box0540_7_valid
    · exact cap_relativeHlawka330Band1Box0540_3_valid
    · exact cap_relativeHlawka330Band1Box0540_8_valid
    · exact cap_relativeHlawka330Band1Box0540_5_valid
    · exact cap_relativeHlawka330Band1Box0540_6_valid
  have hExtra : model_relativeHlawka330Band1Box0541.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0541.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0541,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0541.signs i (model_relativeHlawka330Band1Box0541.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0541 p (27/8 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n64,support_relativeHlawka330Band1Box0541,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0541 valid_relativeHlawka330Band1Box0541
private def model_relativeHlawka330Band1Box0542 : ChartReplay 64 43 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative271d80n64 (by decide) (271/191:ℚ) 941074683494919341308975960048772123825260911551715347328946549648928530065058618430175960155763970521450890073786348223273347578756354962820952182152950272755509209543980068697916722241975392376855352256300891469893702990548335581936575358482787108040200237274023666097104051066055654994488017123392460867147978340016688840070737442455570104053436233405865923190216164243175915706900969169603559635523069994315171369988028495103366800934463559296579365399609733414325605959709215320216793457127821508314836083570049443230273595592612006427176989367416476803340193192858025789969536090707946838702399843294396997026312143790558638913480246029703713971920633828468617016935068613591804166881429053465265395504587131340617733417058351697195473932916040102567756870932260274978940756183195686348270379784484655185722529364862587334039005030776203646861500607982955380630629705587483115041248387178768169202877961436685463388159533570451026328944756946712349987479864942844872262733826620435871583680236926921516414765572440096610315292172355041871962554642237838903510700531044921250776613554892594323668859260962647 j.val
  caps := ![cap_relativeHlawka330Band1Box0540_2,cap_relativeHlawka330Band1Box0540_6,cap_relativeHlawka330Band1Box0540_3,cap_relativeHlawka330Band1Box0540_0,cap_relativeHlawka330Band1Box0540_1,cap_relativeHlawka330Band1Box0540_8,cap_relativeHlawka330Band1Box0540_5,cap_relativeHlawka330Band1Box0540_4,cap_relativeHlawka330Band1Box0540_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0542_0 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3783190586054016172545530526567283628772662616070292523098460974556833145554057975226251982573410292797269251148608153709133797693277490912989398746317719605100820133066096043258762496075304907787176941492507564753848836425648132819375900232069249 (-218957080418574134448227/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0542_1 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3782722652931802663207507792475511620179432402848982581101181451134148005826884966803147597533348810892718077035792376321565956141319984187187409539612596096483155380800141351516302279711271307685127264314850669995456174479039627692507981732589826 (-109464997736932402034707/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0542_2 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3776063442361728465041911471542853338050309588255863845520421787438231289005622668713761764735508275462301202971962984295776038234481299262527251324265558487482868699470124410985406733700560832129047324313000698124008776877002150988635961808072962 (-437089168981018720603801/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0542_3 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3782781597137511786294270230351041958161095969052673063992988374762659404941336499411527316294830363379483350508543853539805672609323140269316978001734390119885975676689042308308697055893785882317804365835262042411971866436762560279022094750040194 (-109466704704764133122677/25125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0542_4 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3780096288747052183100237448553562118826493650638636918035683068369753246808809680104487798419375175787531543888780210207405654348981253572922104637398603598396212160061611693658264377014265369001613588088677617027674113400167860911723639945507078 (-54694497888277236806651/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0542_5 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3783430973183707521758543270028499234948804268839727146583873816889488102203836477754403975352999499619731612516778700003278716470992124453171125629198654358412901713343647395177688884284515702398027019660811864985016479249073666141908405086269698 (-87588397275580691978699/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0542_6 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3782572518419337469643109829072137673909081746388491284140010900468996145670476644382818815359200997528638551607917883700977855631154674991319402571536766730792113313491609681250774318787056394504578455948538337791018636067855052026853066451341442 (-437842618047780955070689/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0542_7 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3780043621851804395871313218097149099185355818739303932326972164411242182400001269858677817619479104721586176927922597386041496519259026467322328262997091712429059244415139242277142297760042152393263087215490595371185729002785694740021264535466246 (-437549890383990138529981/100500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0542 : ChartTree 43 9 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band1Box0542_0)
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0542_1)
            (.leaf leaf_relativeHlawka330Band1Box0542_2))
          (.leaf leaf_relativeHlawka330Band1Box0542_3))
        (.leaf leaf_relativeHlawka330Band1Box0542_4))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0542_5)
          (.leaf leaf_relativeHlawka330Band1Box0542_6))
        (.leaf leaf_relativeHlawka330Band1Box0542_7)))

private theorem support_relativeHlawka330Band1Box0542 : ∀ j, ((model_relativeHlawka330Band1Box0542.support j).witness).Valid supportGridRelative271d80n64 (271/191:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band1Box0542_0_valid : leaf_relativeHlawka330Band1Box0542_0.Valid model_relativeHlawka330Band1Box0542 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0542) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band1Box0542_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0542_1_valid : leaf_relativeHlawka330Band1Box0542_1.Valid model_relativeHlawka330Band1Box0542 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0542) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band1Box0542_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0542_2_valid : leaf_relativeHlawka330Band1Box0542_2.Valid model_relativeHlawka330Band1Box0542 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0542) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0542_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0542_3_valid : leaf_relativeHlawka330Band1Box0542_3.Valid model_relativeHlawka330Band1Box0542 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0542) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0542_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0542_4_valid : leaf_relativeHlawka330Band1Box0542_4.Valid model_relativeHlawka330Band1Box0542 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0542) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0542_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0542_5_valid : leaf_relativeHlawka330Band1Box0542_5.Valid model_relativeHlawka330Band1Box0542 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0542) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0542_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0542_6_valid : leaf_relativeHlawka330Band1Box0542_6.Valid model_relativeHlawka330Band1Box0542 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0542) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0542_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0542_7_valid : leaf_relativeHlawka330Band1Box0542_7.Valid model_relativeHlawka330Band1Box0542 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0542) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0542_7 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0542 : tree_relativeHlawka330Band1Box0542.Valid model_relativeHlawka330Band1Box0542 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band1Box0542_0_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0542_1_valid,leaf_relativeHlawka330Band1Box0542_2_valid⟩,leaf_relativeHlawka330Band1Box0542_3_valid⟩,leaf_relativeHlawka330Band1Box0542_4_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0542_5_valid,leaf_relativeHlawka330Band1Box0542_6_valid⟩,leaf_relativeHlawka330Band1Box0542_7_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0542 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(271/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0542.orders model_relativeHlawka330Band1Box0542.signs := by
    simpa only [model_relativeHlawka330Band1Box0542,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0542.orders model_relativeHlawka330Band1Box0542.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0542.orders model_relativeHlawka330Band1Box0542.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0542.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0540_2_valid
    · exact cap_relativeHlawka330Band1Box0540_6_valid
    · exact cap_relativeHlawka330Band1Box0540_3_valid
    · exact cap_relativeHlawka330Band1Box0540_0_valid
    · exact cap_relativeHlawka330Band1Box0540_1_valid
    · exact cap_relativeHlawka330Band1Box0540_8_valid
    · exact cap_relativeHlawka330Band1Box0540_5_valid
    · exact cap_relativeHlawka330Band1Box0540_4_valid
    · exact cap_relativeHlawka330Band1Box0540_7_valid
  have hExtra : model_relativeHlawka330Band1Box0542.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0542.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0542,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0542.signs i (model_relativeHlawka330Band1Box0542.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0542 p (27/8 : ℝ) (271/80:ℚ) (271/191:ℚ) supportGridRelative271d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative271d80n64,support_relativeHlawka330Band1Box0542,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0542 valid_relativeHlawka330Band1Box0542
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (27/8 : ℝ)≤p) (hb : p≤(271/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0540 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0541 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0542 p ha hb X h he ht

#print axioms solution
