-- Prove2me | solution 1 for Hlawka330.b0r46
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:14:21.335831+00:00
-- url     : https://prove2.me/submissions/67a6e251-3520-4e26-bc2d-77d69c77a977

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

def gridExponentsRelative133d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111914586429, 10111914586432), (10224202940460, 10224202940463), (10336863420827, 10336863420830),
  (10449894405970, 10449894405973), (10563294293641, 10563294293644), (10677061500541, 10677061500544), (10791194461948, 10791194461951),
  (10905691631365, 10905691631368), (11020551480177, 11020551480180), (11135772497313, 11135772497316), (11251353188919, 11251353188922),
  (11367292078040, 11367292078043), (11483587704308, 11483587704311), (11600238623640, 11600238623643), (11717243407945, 11717243407948),
  (11834600644831, 11834600644834), (11952308937329, 11952308937332), (12070366903616, 12070366903619), (12188773176753, 12188773176756),
  (12307526404417, 12307526404420), (12426625248654, 12426625248657), (12546068385626, 12546068385629), (12665854505370, 12665854505373),
  (12785982311563, 12785982311566), (12906450521290, 12906450521293), (13027257864818, 13027257864821), (13148403085376, 13148403085379),
  (13269884938942, 13269884938945), (13391702194027, 13391702194030), (13513853631476, 13513853631479), (13636338044264, 13636338044267),
  (13759154237298, 13759154237301), (13882301027231, 13882301027234), (14005777242265, 14005777242268), (14129581721978, 14129581721981),
  (14253713317137, 14253713317140), (14378170889524, 14378170889527), (14502953311765, 14502953311768), (14628059467165, 14628059467168),
  (14753488249535, 14753488249538), (14879238563041, 14879238563044), (15005309322039, 15005309322042), (15131699450924, 15131699450927),
  (15258407883980, 15258407883983), (15385433565227, 15385433565230), (15512775448284, 15512775448287), (15640432496219, 15640432496222),
  (15768403681415, 15768403681418), (15896687985434, 15896687985437), (16025284398879, 16025284398882), (16154191921269, 16154191921272),
  (16283409560908, 16283409560911), (16412936334759, 16412936334762), (16542771268320, 16542771268323), (16672913395509, 16672913395512),
  (16803361758538, 16803361758541), (16934115407803, 16934115407806), (17065173401764, 17065173401767), (17196534806842, 17196534806845),
  (17328198697302, 17328198697305), (17460164155148, 17460164155151), (17592430270018, 17592430270021), (17724996139084, 17724996139087),
  (17857860866941, 17857860866944), (17991023565519, 17991023565522), (18124483353978, 18124483353981), (18258239358613, 18258239358616),
  (18392290712761, 18392290712764), (18526636556710, 18526636556713), (18661276037606, 18661276037609), (18796208309363, 18796208309366),
  (18931432532579, 18931432532582), (19066947874447, 19066947874450), (19202753508671, 19202753508674), (19338848615386, 19338848615389),
  (19475232381071, 19475232381074), (19611903998475, 19611903998478), (19748862666534, 19748862666537), (19886107590295, 19886107590298),
  (20023637980843, 20023637980846), (20161453055219, 20161453055222), (20299552036355, 20299552036358), (20437934152996, 20437934152999),
  (20576598639634, 20576598639637), (20715544736432, 20715544736435), (20854771689161, 20854771689164), (20994278749131, 20994278749134),
  (21134065173123, 21134065173126), (21274130223327, 21274130223330), (21414473167273, 21414473167276), (21555093277775, 21555093277778),
  (21695989832861, 21695989832864), (21837162115719, 21837162115722), (21978609414632, 21978609414635), (22120331022923, 22120331022926),
  (22262326238893, 22262326238896), (22404594365766, 22404594365769), (22547134711633, 22547134711636), (22689946589395, 22689946589398),
  (22833029316709, 22833029316712), (22976382215937, 22976382215940), (23120004614088, 23120004614091), (23263895842772, 23263895842775),
  (23408055238142, 23408055238145), (23552482140851, 23552482140854), (23697175895997, 23697175896000), (23842135853076, 23842135853079),
  (23987361365932, 23987361365935), (24132851792714, 24132851792717), (24278606495825, 24278606495828), (24424624841878, 24424624841881),
  (24570906201649, 24570906201652), (24717449950036, 24717449950039), (24864255466011, 24864255466014), (25011322132578, 25011322132581),
  (25158649336732, 25158649336735), (25306236469414, 25306236469417), (25454082925473, 25454082925476), (25602188103622, 25602188103625),
  (25750551406400, 25750551406403), (25899172240129, 25899172240132), (26048050014880, 26048050014883), (26197184144430, 26197184144433),
  (26346574046228, 26346574046231), (26496219141353, 26496219141356), (26646118854479, 26646118854482), (26796272613842, 26796272613845),
  (26946679851197, 26946679851200)
]

def supportGridRelative133d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative133d40n128[i.val]!⟩

theorem supportGridValidRelative133d40n128 : supportGridRelative133d40n128.Valid (133/93:ℚ) (133/93:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (531/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (232269889797/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (50041997203/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1232269889797/1000000000000 : ℝ) ^ (531/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1232269889797/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(531/160:ℚ)) ⟨1232269889797, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6962021404233/5000000000000 : ℝ) ^ (531/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6962021404233/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(531/160:ℚ)) ⟨6962021404233, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (531/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(234770611/194700000:ℚ),(287042047/129800000:ℚ),(22401/31250:ℚ),(232269889797/1000000000000:ℚ),(50041997203/312500000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0460_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(30321/12500000:ℚ),(30321/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0460_0_valid : cap_relativeHlawka330Band0Box0460_0.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0460_0) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0460_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001037/2500000000000:ℚ),(30321/12500000:ℚ),(1206371/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0460_1_valid : cap_relativeHlawka330Band0Box0460_1.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0460_1) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0460_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9975904911779/10000000000000:ℚ),(86807/4000000:ℚ),(242397/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0460_2_valid : cap_relativeHlawka330Band0Box0460_2.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0460_2) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0460_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001037/2500000000000:ℚ),(1206371/100000000:ℚ),(30321/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0460_3_valid : cap_relativeHlawka330Band0Box0460_3.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0460_3) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0460_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2487961403007/2500000000000:ℚ),(1084329/50000000:ℚ),(1084329/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0460_4_valid : cap_relativeHlawka330Band0Box0460_4.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0460_4) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0460_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987952454101/5000000000000:ℚ),(150691/12500000:ℚ),(86807/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0460_5_valid : cap_relativeHlawka330Band0Box0460_5.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0460_5) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0460_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001037/2500000000000:ℚ),(1206371/100000000:ℚ),(1206371/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0460_6_valid : cap_relativeHlawka330Band0Box0460_6.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0460_6) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0460_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987952454101/5000000000000:ℚ),(86807/4000000:ℚ),(150691/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0460_7_valid : cap_relativeHlawka330Band0Box0460_7.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0460_7) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0460 : ChartReplay 128 110 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative133d40n128 (by decide) (133/93:ℚ) 3019390808745351253062822633364889952902535792784031289088658342984553507833841081798733047670600381542116161146450518707324601383496299060572316255185815067502132650142702422887555956008939384674512536860981461007457276846002978677365316244029001442723185191677614994033638209658094505257441547669578358076397687922611643996506808983521850064837520627300240381318959082424004662939931228798710724909205699988049637236239381917886233849033885665943503534974183823095036733755593761630409981541825908980326960685867070487477866164177865263991374339545832931660084579314197969343386574241738521054385199832320094034539773282088058176133292987508676391607291628850717304396579598799371940880065505153526231811968429265824803470310321146508856678576521922963361834759905516818175418850121807029752152520277475436829925088420228093381517880023785639435438355211890973817551398238012189971915519302526398455937303849082002595031716693507236284007638733623229554799670840347950790662479253808595819250029629661917700056692947305012382173360142343239493342742753713722871466757127181368049377503147872413040711168921287213749064510994616797513893799404947493005224070993128111151835372563822375616170999634458643491961419959580369600635812321304697394727327306970324848341308957853485931103546328000372453173935632124259864930252071158108926099877221449243295487033469166594175382327950485488852398615887547619769719999527371418189034381884224323879163858438358831889620712032467446077915298844616444459708521887087909432879830173523178191568100700184289224194586574990635550631694744081778700856770889197965754240452618599221106139059301174860955137247885889564154824747447736358644246192426345844430176756414634400934454446492632058524235081597172157711489233056167186986321314726777865500220172214558976260529902859004880170638020593695626177206995071146727516129783463463565296376939238512668678822689058233070440689716870146986703330619800841049048358005162202623594344280377425363169547726244657238686250695361183322736638369502473597151676063301459961589961394072207334353948253595611173920819735700005985134114146964233562125607277934120069217776454133783326104508794690055140818165441108673729482162659969870643820580917664000790010080062232916459237299567291011063556595521159435927419492678734707052107005985894695964129818409004454244827234635193052784843271841118092310686993658317305959061807259194607482830315297538783678677014523036093074931287610553427164101489236971249474901469517785944139908301842889354605795955000033237189590230248861282696960896333384256512788126520020378933371381585007320744503416013316433502682570692291145500361347825869195385685414657602197420798637775072175456239020426891075210906364093504474204902973383560131919787457124155873783621182504551198963720472125142910991078756059335986149977771853301725746717180 j.val
  caps := ![cap_relativeHlawka330Band0Box0460_0,cap_relativeHlawka330Band0Box0460_1,cap_relativeHlawka330Band0Box0460_2,cap_relativeHlawka330Band0Box0460_3,cap_relativeHlawka330Band0Box0460_4,cap_relativeHlawka330Band0Box0460_5,cap_relativeHlawka330Band0Box0460_6,cap_relativeHlawka330Band0Box0460_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0460_0 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3676697212221580195228577325808559387130543005571265308979214813911934278014501928762327343897416491235354559418062174009092590935750345035044654196269728799397654921275870761566885640861060891326639809468796459794763222519637087911921298170011904 (-343539967497354161514957/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_1 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3676445520723670420397527582274281549677583780230638842474423258647644240305483435874987513611120179744976217464386618970686682499580433874523666008828670813767360869486200956095473459998685836470772322983145957581788742963638528838861731381207298 (-687032906931231242621741/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_2 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3676611856427453653482309507321650173313640257535031484653509168012074485449380952864156807513132774209778802566484514155279536827136164170060533699700795309044170820961125458800569581293446744985609833577680036193449088767868354257980154043523328 (-687063997303808873130609/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_3 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3676376496355517423056045660774450753369641467008648218506071925103340987961773832119457382236178700494952375300500281741647437819393344816508509502612380161295088666627304446004331849693919368573842462665308543873730188179042423600043337258983682 (-687020007182693984159543/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_4 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3676476256102696927345967112121273053314334367591643880470799319703057764280104868003211730419688237678805015305975215088819519134718732282909512743328679464516656111420764282158144458319335695257411453732878244191236273837294669839814871512080643 (-343519326819585804631401/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_5 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3676389545868137934551330299058807695687184966849199289163043847667252793511173875116261787493805631839733161487594575634916729220708405071094005613252177564654006550176975758142233938579980246001884268643214521563589112365943279359355383343046915 (-687022455941352768443411/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_6 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3675199122963349647624376958518334370817433675451439514303427568367047557382177048404408877809966683516558788796071355859772350738232283262786099518238001858876065813393140504853064094033626599693228135534441522002176467806443768094140806021341440 (-68679999890544323195127/16225000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_7 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3675065033360613384177728106463394765157668778746074744264679050471483503667584212180570525319251555634768445590448442390364016131613922172102075671945875511316325590191859151791411189427143708542954372472217298591741118946244055718481167617712386 (-171693732658405080953763/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_8 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3675231343017464791981435250780094381173687555063194855656726689684503339795824605941409904825344938183605805400628810895246083117157599751316610431448749538052077697600501326236927347037174345807983933388883320181622235773721307598607732443537664 (-686806001173705802020661/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_9 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3675218475833363653501374216093521601443558834224671138731616248067353051572231216986089515798638159235054185124571059252442967965961863351271987228155439867758229810149756911153890704583317918373602038844558933275293818404777310172652518250995970 (-686803593301778378241537/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_10 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3674003490672285002279512352852704265760915354823064957917860755732804767352944739973870977675715076594234308627432934555876127721292056141381333917034672832039866266703815767714174661654240128095241268226548206753199369533826718643652799948345474 (-171644138988106750741533/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_11 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3676801347853231081381117044157525768320204297752460767674621724183309744832409998051828422530261060546909321937627311319506045009199239018850772013988367136833569897684904675955988008767955730741011730726989137935129598871703623105231489014784262 (-171774851066114519279033/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_12 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3676741518051855008288378963060274474283590344763954059809112993596347960632493925046386090408806012547333069946599465769140184821104849200413895310707598857265921871455376775375640861991668192302886205706138992437142479686401623681398760058216707 (-13741764498112134062923/3245000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0460_13 : ReplayLeaf 110 8 := (decodeReplayLeaf 16 3672104487046277664509105529844783361178038077953144633559148739520479874706344175754819052014182723486328668139957090940452545319082975881617148685310657670185803675164833390933227317511861409297170276297854045744563868635325946133076051451228290 (-343110841955334576365009/81125000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0460 : ChartTree 110 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0460_0)
            (.leaf leaf_relativeHlawka330Band0Box0460_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0460_2)
            (.leaf leaf_relativeHlawka330Band0Box0460_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0460_4)
            (.leaf leaf_relativeHlawka330Band0Box0460_5))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0460_6)
              (.leaf leaf_relativeHlawka330Band0Box0460_7))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0460_8)
              (.leaf leaf_relativeHlawka330Band0Box0460_9)))))
      (.leaf leaf_relativeHlawka330Band0Box0460_10))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0460_11)
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0460_12)
        (.leaf leaf_relativeHlawka330Band0Box0460_13)))

private def supportIndex_relativeHlawka330Band0Box0460 {n : ℕ} (start : ℕ) (h : start+n≤110)
    (j : Fin n) : Fin 110 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0460_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0460.support (supportIndex_relativeHlawka330Band0Box0460 0 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0460_through110 : ∀ j : Fin 46, ((model_relativeHlawka330Band0Box0460.support (supportIndex_relativeHlawka330Band0Box0460 64 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0460 : ∀ j, ((model_relativeHlawka330Band0Box0460.support j).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0460 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0460_through64 a
    rwa [hEq] at hValid
  by_cases ht110 : j.val<110
  · let a : Fin 46 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0460 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0460_through110 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0460_0_valid : leaf_relativeHlawka330Band0Box0460_0.Valid model_relativeHlawka330Band0Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0460_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_1_valid : leaf_relativeHlawka330Band0Box0460_1.Valid model_relativeHlawka330Band0Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0460_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_2_valid : leaf_relativeHlawka330Band0Box0460_2.Valid model_relativeHlawka330Band0Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0460_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_3_valid : leaf_relativeHlawka330Band0Box0460_3.Valid model_relativeHlawka330Band0Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0460_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_4_valid : leaf_relativeHlawka330Band0Box0460_4.Valid model_relativeHlawka330Band0Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0460_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_5_valid : leaf_relativeHlawka330Band0Box0460_5.Valid model_relativeHlawka330Band0Box0460 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0460_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_6_valid : leaf_relativeHlawka330Band0Box0460_6.Valid model_relativeHlawka330Band0Box0460 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0460_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_7_valid : leaf_relativeHlawka330Band0Box0460_7.Valid model_relativeHlawka330Band0Box0460 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0460_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_8_valid : leaf_relativeHlawka330Band0Box0460_8.Valid model_relativeHlawka330Band0Box0460 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0460_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_9_valid : leaf_relativeHlawka330Band0Box0460_9.Valid model_relativeHlawka330Band0Box0460 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0460_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_10_valid : leaf_relativeHlawka330Band0Box0460_10.Valid model_relativeHlawka330Band0Box0460 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0460_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_11_valid : leaf_relativeHlawka330Band0Box0460_11.Valid model_relativeHlawka330Band0Box0460 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0460_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_12_valid : leaf_relativeHlawka330Band0Box0460_12.Valid model_relativeHlawka330Band0Box0460 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0460_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0460_13_valid : leaf_relativeHlawka330Band0Box0460_13.Valid model_relativeHlawka330Band0Box0460 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0460) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0460_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0460 : tree_relativeHlawka330Band0Box0460.Valid model_relativeHlawka330Band0Box0460 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0460_0_valid,leaf_relativeHlawka330Band0Box0460_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0460_2_valid,leaf_relativeHlawka330Band0Box0460_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0460_4_valid,leaf_relativeHlawka330Band0Box0460_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0460_6_valid,leaf_relativeHlawka330Band0Box0460_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0460_8_valid,leaf_relativeHlawka330Band0Box0460_9_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0460_10_valid⟩,⟨leaf_relativeHlawka330Band0Box0460_11_valid,⟨leaf_relativeHlawka330Band0Box0460_12_valid,leaf_relativeHlawka330Band0Box0460_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0460 (p : ℝ) (hpa : (531/160 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (234770611/194700000 : ℝ) (287042047/129800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0460.orders model_relativeHlawka330Band0Box0460.signs := by
    simpa only [model_relativeHlawka330Band0Box0460,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0460.orders model_relativeHlawka330Band0Box0460.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0460.orders model_relativeHlawka330Band0Box0460.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0460.caps j).Valid (531/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0460_0_valid
    · exact cap_relativeHlawka330Band0Box0460_1_valid
    · exact cap_relativeHlawka330Band0Box0460_2_valid
    · exact cap_relativeHlawka330Band0Box0460_3_valid
    · exact cap_relativeHlawka330Band0Box0460_4_valid
    · exact cap_relativeHlawka330Band0Box0460_5_valid
    · exact cap_relativeHlawka330Band0Box0460_6_valid
    · exact cap_relativeHlawka330Band0Box0460_7_valid
  have hExtra : model_relativeHlawka330Band0Box0460.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0460.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0460,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0460.signs i (model_relativeHlawka330Band0Box0460.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0460 p (531/160 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridRelative133d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative133d40n128,support_relativeHlawka330Band0Box0460,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0460 valid_relativeHlawka330Band0Box0460
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (531/160 : ℝ)≤p) (hb : p≤(133/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (234770611/194700000 : ℝ) (287042047/129800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0460 p ha hb X h he ht

#print axioms solution
