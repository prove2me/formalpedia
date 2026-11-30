-- Prove2me | solution 1 for Hlawka330.b2r3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:28:28.911047+00:00
-- url     : https://prove2.me/submissions/0895b1b0-3b3d-4217-8ab8-c0aa24461ccc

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

def gridExponentsRelative109d32n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221901025805, 10221901025808), (10445225389193, 10445225389196), (10669960446077, 10669960446080),
  (10896093852346, 10896093852349), (11123613552424, 11123613552427), (11352507768427, 11352507768430), (11582764989883, 11582764989886),
  (11814373963962, 11814373963965), (12047323686208, 12047323686211), (12281603391710, 12281603391713), (12517202546718, 12517202546721),
  (12754110840654, 12754110840657), (12992318178498, 12992318178501), (13231814673533, 13231814673536), (13472590640428, 13472590640431),
  (13714636588625, 13714636588628), (13957943216037, 13957943216040), (14202501403013, 14202501403016), (14448302206575, 14448302206578),
  (14695336854902, 14695336854905), (14943596742050, 14943596742053), (15193073422899, 15193073422902), (15443758608301, 15443758608304),
  (15695644160442, 15695644160445), (15948722088384, 15948722088387), (16202984543788, 16202984543791), (16458423816812, 16458423816815),
  (16715032332166, 16715032332169), (16972802645324, 16972802645327), (17231727438885, 17231727438888), (17491799519064, 17491799519067),
  (17753011812326, 17753011812329), (18015357362138, 18015357362141), (18278829325850, 18278829325853), (18543420971677, 18543420971680),
  (18809125675808, 18809125675811), (19075936919602, 19075936919605), (19343848286894, 19343848286897), (19612853461394, 19612853461397),
  (19882946224174, 19882946224177), (20154120451243, 20154120451246), (20426370111210, 20426370111213), (20699689263015, 20699689263018),
  (20974072053749, 20974072053752), (21249512716534, 21249512716537), (21526005568487, 21526005568490), (21803545008735, 21803545008738),
  (22082125516507, 22082125516510), (22361741649281, 22361741649284), (22642388040988, 22642388040991), (22924059400280, 22924059400283),
  (23206750508845, 23206750508848), (23490456219777, 23490456219780), (23775171455997, 23775171456000), (24060891208719, 24060891208722),
  (24347610535965, 24347610535968), (24635324561126, 24635324561129), (24924028471558, 24924028471561), (25213717517230, 25213717517233),
  (25504387009403, 25504387009406), (25796032319352, 25796032319355), (26088648877121, 26088648877124), (26382232170317, 26382232170320),
  (26676777742938, 26676777742941)
]

def supportGridRelative109d32n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative109d32n64[i.val]!⟩

theorem supportGridValidRelative109d32n64 : supportGridRelative109d32n64.Valid (109/77:ℚ) (109/77:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (17/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (11306742163/50000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1552980119343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (61306742163/50000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(61306742163/50000000000:ℚ)) (y:=(2:ℚ)) (p:=(17/5:ℚ)) ⟨61306742163, 50000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13814328551943/10000000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13814328551943/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(17/5:ℚ)) ⟨13814328551943, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (17/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(12359/10000:ℚ),(2150439/1000000:ℚ),(361943/500000:ℚ),(11306742163/50000000000:ℚ),(1552980119343/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0030_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0030_0_valid : cap_relativeHlawka330Band2Box0030_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0030_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0030_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0030_1_valid : cap_relativeHlawka330Band2Box0030_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0030_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0030_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0030_2_valid : cap_relativeHlawka330Band2Box0030_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0030_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0030_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(525917/50000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0030_3_valid : cap_relativeHlawka330Band2Box0030_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0030_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0030_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0030_4_valid : cap_relativeHlawka330Band2Box0030_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0030_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0030_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(39971/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0030_5_valid : cap_relativeHlawka330Band2Box0030_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0030_5) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0030_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9957402570101/10000000000000:ℚ),(475953/25000000:ℚ),(475953/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0030_6_valid : cap_relativeHlawka330Band2Box0030_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0030_6) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0030_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(525917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0030_7_valid : cap_relativeHlawka330Band2Box0030_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0030_7) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0030_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(39971/20000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0030_8_valid : cap_relativeHlawka330Band2Box0030_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0030_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0030 : ChartReplay 64 90 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative109d32n64 (by decide) (109/77:ℚ) 25049045994391770751920197092986352676966628954167334983381010659613164216413606372285850374208217610065054757879531814275935766836575822798629368531540371172567939088201361590650803990324141303359673261392656866376026342709406587899533578503209632567659352933913086350583222192894522934101206648767117802471074643709089534484250000100253302874151846774348212270390816723199797985625456429313500731291812810784603127928033150672850417411989810152646579484142945208608457828854421239429286218067769599070095590726260887934725720649944628805124478039921961093613085325717436026021813944330765705370193248658763890127011296258098030071519312475303858414126981308421147521075033570531387340895329462234156980157501745990565903007478669158386609770322758847197799258185567833035055375473034436243707671857405628121270203904133559103084686695493969832647202490339034548759059475290399225783409939325317008339660040394387237964144887852506311687873358819490126025984410522406125412231564015449218146860477518290632079528087607306571021185291373322467854411155108749125336351678444483380833338754158094787449142109873947732744915783093033238000217900715061167082907186399717379306756288529331216776785942995637200510585477182224639338241743315618072306166976583038516175935405723151319536907422493119732715778642311531268314571152455098225679709843137148344173102452416411162896482779701627173405260708575254558606452500337186568444546313969622680474743172416867911115579294248270532930869081327265167052766100606251463821305178906426534763427178922465845262194083087821723617238789268532316597898391191808912438361170261476285604975789334404150329025474188289960660665163968498534580753204628143230042864712369609359681211803000313675677407793063323649976190954810436210934454177266265224117011448667481383024017104491313363180801076008441260315162258242851365112272619143201304666439171000507272732918770256102178729687313714429215372093462305674697372072667889303703926571544870000172306566171609207510141242279442153113993552396880323906331120564058988100912486038172748910185305327636134412745030227650347590713158708714694557143144698395747138072057125258572265256318806119193927569062903177641635635136465558124534159526045548171010560161666193499892294296683078841582510991166838008641510227559718136319384753733470903643246973960 j.val
  caps := ![cap_relativeHlawka330Band2Box0030_0,cap_relativeHlawka330Band2Box0030_1,cap_relativeHlawka330Band2Box0030_2,cap_relativeHlawka330Band2Box0030_3,cap_relativeHlawka330Band2Box0030_4,cap_relativeHlawka330Band2Box0030_5,cap_relativeHlawka330Band2Box0030_6,cap_relativeHlawka330Band2Box0030_7,cap_relativeHlawka330Band2Box0030_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0030_0 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3832913110131265533764780530237234712480129064809906574258501586196588575951594446985501555785267730367564578019134091493198891943521255674498552945449259863048182383870337937852843035270458467574483937895140614629730992375530199763486724563861760 (-220731177776752699/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0030_1 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3829895000098582996969617227871368312201980064713187029854570297900613054173196598083365430551367173581446130225543027334302244785708100327575537440958343004989582995949481558966800286680506212005513264149211293478121438639518573339185497370984704 (-110278683439658081/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0030_2 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3832973044120367365727475775502502930475443173956545077009401911677192098928376772959177535920503239608091155349774933811616483789066406601522195247587921424134389395171674193268739277380664672400352068986178913982704166011028161442356088830099716 (-55183656568377563/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0030_3 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3829651331055538007515844780516183829036584943101342733027722504606597494058774484183487644141267422213827518947501720192213949127912199270411936929505506495314926473253790195487174653434595306105162341667915504764247594030526488286644850558959744 (-110271666567300207/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0030_4 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3833479422513295581255905274326258226936327900791605331923598937339118328905631613158588054391657439302643588716796577989094118719289662774584641988873021861356637884755843795402031636785824439821484145171716351018523314569973233248280511090458884 (-55190946729047063/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0030_5 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3830464255783858713014363720468936242856995936639484724631234684861625179108598582702266055506746226433428166055997598196344452628978894799576821652475464639868032933707429840843947781766189854081092808573691310166023708496539032579486276568600704 (-220590152683383499/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0030_6 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3832288869373849602238712620398145677518284898778343555579031246711689151930793129173526483811855396512465325829816694977742071509567798048283559208286693001569961303879669651280818918400838517309655183781822901919289380380859460475735486213062913 (-220695224466617539/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0030_7 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3832738413362510312229904283146214887665446833896789412014811941844369147084228990688392652273622833074030038834904520187476918190364179697008796010166315605949667895999786093515413453868551201777794468167544736902175328140227587761910660927521025 (-110360558075553371/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0030_8 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3833542638415750773137612777852697038253110515173859848261254120587281052708659969179369384520389980849368843414257014652425051925355830452220730105383937696969360216323266613244652254965832712382085379817929803437836759195493904094627573130727554 (-55191857746249489/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0030_9 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3831883943778640433051208819967827241377226238537786256546458515583490100848592713206821735726715226184423459104063186564248037492227286900607604005903801488691276279908056338345402457253199214700554934649050001716634979571871717319036448997310722 (-220671906901590477/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0030_10 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3832431476323146545055573297430059085971302956251447607195754541811458722706366024546072930359492642539387398418579183281721182366771452224667945743709112406606124984509399452871160892358055927131074444153351110048594052165007352770983833586041090 (-220703440695156077/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0030_11 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3832904071846076873864518460826654289141025633118901853882676178654678293079242060531230649672680490721843940217797122944675151747352188598219173401897379420788019281799315919184834368667970532871114228888661002718771299055694055559297479176814850 (-110365328414033711/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0030_12 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 3833462075256997718122205536879291015146529572852004824963931973274042746400611217956327618354091674818641739935108538255024446482198474548653179076296354326916020228397918566874921093869776023369262435657215280118525658685431349491989202030735488 (-55190697572066291/12500000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0030 : ChartTree 90 9 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band2Box0030_0)
      (.leaf leaf_relativeHlawka330Band2Box0030_1))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0030_2)
              (.leaf leaf_relativeHlawka330Band2Box0030_3))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0030_4)
              (.leaf leaf_relativeHlawka330Band2Box0030_5)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0030_6)
            (.leaf leaf_relativeHlawka330Band2Box0030_7)))
        (.leaf leaf_relativeHlawka330Band2Box0030_8))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0030_9)
            (.leaf leaf_relativeHlawka330Band2Box0030_10))
          (.leaf leaf_relativeHlawka330Band2Box0030_11))
        (.leaf leaf_relativeHlawka330Band2Box0030_12)))

private def supportIndex_relativeHlawka330Band2Box0030 {n : ℕ} (start : ℕ) (h : start+n≤90)
    (j : Fin n) : Fin 90 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0030_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0030.support (supportIndex_relativeHlawka330Band2Box0030 0 (by decide) j)).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0030_through90 : ∀ j : Fin 26, ((model_relativeHlawka330Band2Box0030.support (supportIndex_relativeHlawka330Band2Box0030 64 (by decide) j)).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0030 : ∀ j, ((model_relativeHlawka330Band2Box0030.support j).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0030 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0030_through64 a
    rwa [hEq] at hValid
  by_cases ht90 : j.val<90
  · let a : Fin 26 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0030 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0030_through90 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0030_0_valid : leaf_relativeHlawka330Band2Box0030_0.Valid model_relativeHlawka330Band2Box0030 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0030_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0030_1_valid : leaf_relativeHlawka330Band2Box0030_1.Valid model_relativeHlawka330Band2Box0030 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0030_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0030_2_valid : leaf_relativeHlawka330Band2Box0030_2.Valid model_relativeHlawka330Band2Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0030_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0030_3_valid : leaf_relativeHlawka330Band2Box0030_3.Valid model_relativeHlawka330Band2Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0030_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0030_4_valid : leaf_relativeHlawka330Band2Box0030_4.Valid model_relativeHlawka330Band2Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0030_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0030_5_valid : leaf_relativeHlawka330Band2Box0030_5.Valid model_relativeHlawka330Band2Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0030_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0030_6_valid : leaf_relativeHlawka330Band2Box0030_6.Valid model_relativeHlawka330Band2Box0030 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0030_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0030_7_valid : leaf_relativeHlawka330Band2Box0030_7.Valid model_relativeHlawka330Band2Box0030 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0030_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0030_8_valid : leaf_relativeHlawka330Band2Box0030_8.Valid model_relativeHlawka330Band2Box0030 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0030_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0030_9_valid : leaf_relativeHlawka330Band2Box0030_9.Valid model_relativeHlawka330Band2Box0030 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0030_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0030_10_valid : leaf_relativeHlawka330Band2Box0030_10.Valid model_relativeHlawka330Band2Box0030 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0030_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0030_11_valid : leaf_relativeHlawka330Band2Box0030_11.Valid model_relativeHlawka330Band2Box0030 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0030_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0030_12_valid : leaf_relativeHlawka330Band2Box0030_12.Valid model_relativeHlawka330Band2Box0030 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0030_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0030 : tree_relativeHlawka330Band2Box0030.Valid model_relativeHlawka330Band2Box0030 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0030_0_valid,leaf_relativeHlawka330Band2Box0030_1_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0030_2_valid,leaf_relativeHlawka330Band2Box0030_3_valid⟩,⟨leaf_relativeHlawka330Band2Box0030_4_valid,leaf_relativeHlawka330Band2Box0030_5_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0030_6_valid,leaf_relativeHlawka330Band2Box0030_7_valid⟩⟩,leaf_relativeHlawka330Band2Box0030_8_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0030_9_valid,leaf_relativeHlawka330Band2Box0030_10_valid⟩,leaf_relativeHlawka330Band2Box0030_11_valid⟩,leaf_relativeHlawka330Band2Box0030_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0030 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(109/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0030.orders model_relativeHlawka330Band2Box0030.signs := by
    simpa only [model_relativeHlawka330Band2Box0030,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0030.orders model_relativeHlawka330Band2Box0030.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0030.orders model_relativeHlawka330Band2Box0030.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0030.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0030_0_valid
    · exact cap_relativeHlawka330Band2Box0030_1_valid
    · exact cap_relativeHlawka330Band2Box0030_2_valid
    · exact cap_relativeHlawka330Band2Box0030_3_valid
    · exact cap_relativeHlawka330Band2Box0030_4_valid
    · exact cap_relativeHlawka330Band2Box0030_5_valid
    · exact cap_relativeHlawka330Band2Box0030_6_valid
    · exact cap_relativeHlawka330Band2Box0030_7_valid
    · exact cap_relativeHlawka330Band2Box0030_8_valid
  have hExtra : model_relativeHlawka330Band2Box0030.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0030.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0030,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0030.signs i (model_relativeHlawka330Band2Box0030.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0030 p (17/5 : ℝ) (109/32:ℚ) (109/77:ℚ) supportGridRelative109d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative109d32n64,support_relativeHlawka330Band2Box0030,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0030 valid_relativeHlawka330Band2Box0030
private def cap_relativeHlawka330Band2Box0031_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(9469/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0031_7_valid : cap_relativeHlawka330Band2Box0031_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0031_7) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0031_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9985648981647/10000000000000:ℚ),(1186077/100000000:ℚ),(180917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0031_8_valid : cap_relativeHlawka330Band2Box0031_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0031_8) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0031_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4979349676341/5000000000000:ℚ),(524721/20000000:ℚ),(361191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0031_9_valid : cap_relativeHlawka330Band2Box0031_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0031_9) (p:=(17/5:ℚ)) (caps:=![⟨(33744603149/10000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(33744603149/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(201340929/2500000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0031 : ChartReplay 64 136 11 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative109d32n64 (by decide) (109/77:ℚ) 19380764870312441492804286028786713057499028610193027030343165922209585508829804539113956774262657090255048732584263743473588047763929095018031438257631517407333233884795387850712652848067506394869866804244427883287770826160660866164502504501927215076090911704493080143971503379295742399880842229038844175388819663217064692894141510723551086735553985555098346369310096070810151498938219119956870565473940902963921482372749020468073941906253130088174725266930506880040073625143822227843652296083374260264988948411320346950283063486636439053069389004057446380542916652700291505004720674126787997280075708729516682566957335895341678542243224493467225772820580622341530237626345329647130298845898567676196274888792789319392514181844052599924758737929248818164605086370859070672353317580346027563367990591498513269613846006740970796923416690492488679308256707383173162859362642217385221937558565583659163773443302999363741992708560996519689516689001312545344262605791988792069146177717513121649480466404115907238133816035739140587294602213509956879541553767218586293630370202485186663969229308368337543253469252555570443099260408676852312198445039984637734818356143577735125064360967915276094373104251173672229770549727780632631418754226902619344841564853906879035522239693465703030314377218636247435848871407503354216241506557901565615562111879156928452272269078364902844570108106656585127244956205822550260389160265772319970403077895527993741864103835277961279927960132186811113930616312495659484018837937561115960745265519078885179296443908462386328919847863658927110873265787355603418129367158296037043036472130667704661892692973451884717460361808450082390475457896188450061359708633685263092185721280788942274809823521736035102158929359387716202340083854815243619035767905170642174766106913615876894804882437394647936600045273768721617819207825184154938560817594534612020822679671379094606566667068238551034377107706082425894439150914654339302704715933779502954455716702336413489813766639004547497149119266840680535426312871914097389741176756326336676390015738067090234602114066636110078820798097288031816940814177411103598410041985266079574136796971725283692440886472022045643815506573186444128259347075571522037585165947715048405820227657899559628028149204902195017964209768911664942224594864447966257394812130553977275840425236188510870983057093957121032797025808104214393692592935670619655488636890967415535329452927115912712148243840525840323381548563918931551556136322617209978778663692142336124855511252479426184085148301202779662467853716017228813409897836410936574159836640219981219473109681912570892120712334051913504348225833447011847706930379291556089957123184465835845830380309838032561331061077130588198808786186629810187006914401512915155761864681795026370566875161654728198239613675573147328876165314847304708539708055854973660272556166090944009554613843348031933288692936253536408247525636077855865506790667428289202023687960207841846136874434002494983826800544584736652407362581059091428239326232185471130620372434996891931712605376069344218676182642036401909759278153898636418085200210905510343345023430516688316219305191323272504718908084755885375063859867793297537028136953341468287326461362347014059958630015072538765851413154848502834061603603243633894564970046744238179136034344285506897826553714936668074562920847107666125610754994289715705532539132008851998569492160847844156357468280873342831333514687408996395255180245727663645792552509426312126624361710611367282924878026160949729497857539832 j.val
  caps := ![cap_relativeHlawka330Band2Box0030_4,cap_relativeHlawka330Band2Box0030_2,cap_relativeHlawka330Band2Box0030_8,cap_relativeHlawka330Band2Box0030_5,cap_relativeHlawka330Band2Box0030_3,cap_relativeHlawka330Band2Box0030_6,cap_relativeHlawka330Band2Box0030_7,cap_relativeHlawka330Band2Box0031_7,cap_relativeHlawka330Band2Box0031_8,cap_relativeHlawka330Band2Box0031_9,cap_relativeHlawka330Band2Box0030_1]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0031_0 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3832311973001982648831008198630698939940508077088112943016795527381315285930246166789452026841110335512530266988476373748989371076185533875489360630407278693815485582431418152581127882105213066671454512557150384821281784861651543939885944618287360 (-110348282752890213/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_1 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3831638451450398616080287874760340075657244880371972545155460711716724523693523434517100224966612727263204039254066020751116659469262082928103557706113722866962608787590915130737410036258547039901980044470447684002215014871674764045976589659734272 (-220657770126409539/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_2 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3833183685654425198550819801912385565663423013760966778207303585846701916602946813044009081089301254110191116721077060817778731036779927382476792072737010711307396327951455818321445797116540380962167177117601277394678214609629025772721902459703424 (-55186689975586383/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_3 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3819978021680214501683939183044563434820772609543633334790778002053410517280148917141392166513663824907407432368087931615852385128515024423378070759971585560629962078238285427621570574476315672237058929480272974255262752119909573302496983288221826 (-109993131536266521/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_4 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3833355048415963236338986079143497511676174490095194419250555692013676258544553003168186395500535394105510922148693466518566111091827492299906322344843425801090678986118796610345607302932793193892807309039843924617997549685898021026823168662634752 (-220756623793169093/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_5 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3831724849121781301565404402822928855204035034033455152220833514300554222943258421719290125062824055091579007177838740371768345676016957098192426930986342450873482163506200891355588301768469254699408804610451002291377090345969550471245077790785792 (-55165687027774527/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_6 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3833527505148620380232152223813686244180044589528811062385825848768288084253401565566432999618438881651210271981320774485535264146336090068151207995190369321002689282733024674362421350134046037061334412315695606038930802414728093765353671046189184 (-220766554010101553/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_7 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3833517893830941206481881134780615736012798821150195911654381159762047284019447936993809820398480555181747209436845681311658304329785336708293395543305886510093609427791005295379179714159111218992193402572195132076254998400276197697003521477902592 (-8830640206852329/2000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_8 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3833218249932364384365610643046673596425279739992953979776955757938536183486413003378990516571583448384198644066365815751726773319709073098558968428614993038741929861151237980695866974117908391416049649769364400786947610246716551213524266291228800 (-220748748874777697/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_9 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3832460779120947741496344019738556292792490400292713647571837761265802063815823055488960491380390407858362826606080464276461359602450950971779434379212447983241095791466144548079084261595946138448467835406916205813832198054739563517198878330089602 (-110352564782498501/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_10 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3832291474066987995565931348070231115242847478632957091518675506183516104818045442039495272368901998569337494897100279618247850110331915193778132239458062351335167258438824991168650954295206948257913543739206851799962436255891080155506724335714560 (-55173844667149977/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_11 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3831543588526318583444253317807022919685504181058574549407472448212936989706922836473692038547023477425233620462456583660073157296474356396569061794643451571576409883694660883577528324000162106550396637531734768106846027264955318001059278257324288 (-110326152308683337/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_12 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3833278418343848105292526857136185225706609507839083304539110894950581594149406649367740914256634889599085942441606264239963766450748800353527793068598935165896559003012497601438998868697145645735857365152166648920044388938028613902689674561151104 (-44150442121036881/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_13 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3820118727203520131877804668956387291690810412514174990385220798281545156557317623865732218446240935005971649063276050654057365960381937270917141805338747725199708711084710126206051560716690454436267340579539596933965786720919044270343878175920258 (-109997183714381109/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_14 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3833121381394567364089386850418601529850443057452634251796954617445225601522861627918268263022812703941420693319466044903807748748640987743976651898700756403793128103305123044741662501324855335069172039275713532598879748101962034924604508784230656 (-220743172442525769/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_15 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3833290556213870142690806790200959030380424036435554032060945173952394863125191527647321100210388192210781880390165648483346871515086312411042747171769884193013085532916372585532227701023228169400025981040775443187221413189473714368289542677922048 (-110376456157733229/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_16 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3831969247478905434486235053801413261090073914758329819818742833717968238056096973040113742167668562108620850067747185658465253941757479642518778964509069034216568608381209512970260158505867877891030506067307055871896069736225976920342014488674560 (-220676820325784781/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_17 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3833191291358386974594367516022990943395857073877197910628101423295001435912859413233129672761427621740609101672939697269633253815095139666190556217529544801869156039687285637432705032795658295516896037094657369899346041838662900453904598244335744 (-3449174872610867/781250000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_18 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3833073637369350695542677026329028823372695684106374754096586539223621466618328435394300141890231049056241748853364966016031365325918137316134750734439055104470828335553218159834042423795177492978104644399626628016154546489174244665803919641215242 (-220740420000993123/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_19 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3832804937225250589709881345821586829037600796611016275474940713420411824435240430691812892348144276639869121810859702394105568376182477051705600489354723370193487579871848789332161539344970267005950772255388887843063370049830332209392549639946496 (-6897654611989091/1562500000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_20 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3832616904427629583846488741968483316424146936654735369884191868661420293571750588147985964189655590135545663799806069812632180872810010333495097684823455457773868418422173595150837015432767797955853920016243115287567188928090124605608826034913539 (-220714113432797803/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_21 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3832163218976880530177306146367041571237797066463093323795502690316467522031786742358186011007269304120837942103077341546085028202633718488036390367938341570223806198341049117197206319336123511666947771230999526550033190194238667778727002903085322 (-110343995979599343/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0031_22 : ReplayLeaf 136 11 := (decodeReplayLeaf 16 3833368853289594444224108678374716001766674842780807833948412989618083589835239135662260697840169589317910881439096003482793414587456503920417322061723635076608911644199492316038085950223416060348558517020670453393198091349709090601224425849094274 (-1766059370996439/400000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0031 : ChartTree 136 11 :=
  .split 1 false
    (.split 2 false
      (.split 0 true
        (.split 0 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0031_0)
            (.leaf leaf_relativeHlawka330Band2Box0031_1))
          (.leaf leaf_relativeHlawka330Band2Box0031_2))
        (.leaf leaf_relativeHlawka330Band2Box0031_3))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band2Box0031_4)
              (.leaf leaf_relativeHlawka330Band2Box0031_5))
            (.leaf leaf_relativeHlawka330Band2Box0031_6))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0031_7)
            (.leaf leaf_relativeHlawka330Band2Box0031_8)))
        (.leaf leaf_relativeHlawka330Band2Box0031_9)))
    (.split 2 false
      (.split 0 true
        (.split 0 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0031_10)
            (.leaf leaf_relativeHlawka330Band2Box0031_11))
          (.leaf leaf_relativeHlawka330Band2Box0031_12))
        (.leaf leaf_relativeHlawka330Band2Box0031_13))
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band2Box0031_14)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band2Box0031_15)
                  (.leaf leaf_relativeHlawka330Band2Box0031_16)))
              (.leaf leaf_relativeHlawka330Band2Box0031_17))
            (.leaf leaf_relativeHlawka330Band2Box0031_18))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0031_19)
              (.leaf leaf_relativeHlawka330Band2Box0031_20))
            (.leaf leaf_relativeHlawka330Band2Box0031_21)))
        (.leaf leaf_relativeHlawka330Band2Box0031_22)))

private def supportIndex_relativeHlawka330Band2Box0031 {n : ℕ} (start : ℕ) (h : start+n≤136)
    (j : Fin n) : Fin 136 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0031_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0031.support (supportIndex_relativeHlawka330Band2Box0031 0 (by decide) j)).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0031_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0031.support (supportIndex_relativeHlawka330Band2Box0031 64 (by decide) j)).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0031_through136 : ∀ j : Fin 8, ((model_relativeHlawka330Band2Box0031.support (supportIndex_relativeHlawka330Band2Box0031 128 (by decide) j)).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0031 : ∀ j, ((model_relativeHlawka330Band2Box0031.support j).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0031 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0031_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0031 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0031_through128 a
    rwa [hEq] at hValid
  by_cases ht136 : j.val<136
  · let a : Fin 8 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0031 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0031_through136 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0031_0_valid : leaf_relativeHlawka330Band2Box0031_0.Valid model_relativeHlawka330Band2Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0031_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_1_valid : leaf_relativeHlawka330Band2Box0031_1.Valid model_relativeHlawka330Band2Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0031_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_2_valid : leaf_relativeHlawka330Band2Box0031_2.Valid model_relativeHlawka330Band2Box0031 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0031_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_3_valid : leaf_relativeHlawka330Band2Box0031_3.Valid model_relativeHlawka330Band2Box0031 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0031_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_4_valid : leaf_relativeHlawka330Band2Box0031_4.Valid model_relativeHlawka330Band2Box0031 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0031_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_5_valid : leaf_relativeHlawka330Band2Box0031_5.Valid model_relativeHlawka330Band2Box0031 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0031_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_6_valid : leaf_relativeHlawka330Band2Box0031_6.Valid model_relativeHlawka330Band2Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0031_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_7_valid : leaf_relativeHlawka330Band2Box0031_7.Valid model_relativeHlawka330Band2Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band2Box0031_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_8_valid : leaf_relativeHlawka330Band2Box0031_8.Valid model_relativeHlawka330Band2Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0031_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_9_valid : leaf_relativeHlawka330Band2Box0031_9.Valid model_relativeHlawka330Band2Box0031 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0031_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_10_valid : leaf_relativeHlawka330Band2Box0031_10.Valid model_relativeHlawka330Band2Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0031_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_11_valid : leaf_relativeHlawka330Band2Box0031_11.Valid model_relativeHlawka330Band2Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0031_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_12_valid : leaf_relativeHlawka330Band2Box0031_12.Valid model_relativeHlawka330Band2Box0031 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0031_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_13_valid : leaf_relativeHlawka330Band2Box0031_13.Valid model_relativeHlawka330Band2Box0031 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0031_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_14_valid : leaf_relativeHlawka330Band2Box0031_14.Valid model_relativeHlawka330Band2Box0031 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0031_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_15_valid : leaf_relativeHlawka330Band2Box0031_15.Valid model_relativeHlawka330Band2Box0031 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0031_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_16_valid : leaf_relativeHlawka330Band2Box0031_16.Valid model_relativeHlawka330Band2Box0031 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0031_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_17_valid : leaf_relativeHlawka330Band2Box0031_17.Valid model_relativeHlawka330Band2Box0031 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0031_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_18_valid : leaf_relativeHlawka330Band2Box0031_18.Valid model_relativeHlawka330Band2Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0031_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_19_valid : leaf_relativeHlawka330Band2Box0031_19.Valid model_relativeHlawka330Band2Box0031 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0031_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_20_valid : leaf_relativeHlawka330Band2Box0031_20.Valid model_relativeHlawka330Band2Box0031 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0031_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_21_valid : leaf_relativeHlawka330Band2Box0031_21.Valid model_relativeHlawka330Band2Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band2Box0031_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0031_22_valid : leaf_relativeHlawka330Band2Box0031_22.Valid model_relativeHlawka330Band2Box0031 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0031) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0031_22 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0031 : tree_relativeHlawka330Band2Box0031.Valid model_relativeHlawka330Band2Box0031 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0031_0_valid,leaf_relativeHlawka330Band2Box0031_1_valid⟩,leaf_relativeHlawka330Band2Box0031_2_valid⟩,leaf_relativeHlawka330Band2Box0031_3_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0031_4_valid,leaf_relativeHlawka330Band2Box0031_5_valid⟩,leaf_relativeHlawka330Band2Box0031_6_valid⟩,⟨leaf_relativeHlawka330Band2Box0031_7_valid,leaf_relativeHlawka330Band2Box0031_8_valid⟩⟩,leaf_relativeHlawka330Band2Box0031_9_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0031_10_valid,leaf_relativeHlawka330Band2Box0031_11_valid⟩,leaf_relativeHlawka330Band2Box0031_12_valid⟩,leaf_relativeHlawka330Band2Box0031_13_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0031_14_valid,⟨leaf_relativeHlawka330Band2Box0031_15_valid,leaf_relativeHlawka330Band2Box0031_16_valid⟩⟩,leaf_relativeHlawka330Band2Box0031_17_valid⟩,leaf_relativeHlawka330Band2Box0031_18_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0031_19_valid,leaf_relativeHlawka330Band2Box0031_20_valid⟩,leaf_relativeHlawka330Band2Box0031_21_valid⟩⟩,leaf_relativeHlawka330Band2Box0031_22_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0031 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(109/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0031.orders model_relativeHlawka330Band2Box0031.signs := by
    simpa only [model_relativeHlawka330Band2Box0031,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0031.orders model_relativeHlawka330Band2Box0031.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0031.orders model_relativeHlawka330Band2Box0031.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0031.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0030_4_valid
    · exact cap_relativeHlawka330Band2Box0030_2_valid
    · exact cap_relativeHlawka330Band2Box0030_8_valid
    · exact cap_relativeHlawka330Band2Box0030_5_valid
    · exact cap_relativeHlawka330Band2Box0030_3_valid
    · exact cap_relativeHlawka330Band2Box0030_6_valid
    · exact cap_relativeHlawka330Band2Box0030_7_valid
    · exact cap_relativeHlawka330Band2Box0031_7_valid
    · exact cap_relativeHlawka330Band2Box0031_8_valid
    · exact cap_relativeHlawka330Band2Box0031_9_valid
    · exact cap_relativeHlawka330Band2Box0030_1_valid
  have hExtra : model_relativeHlawka330Band2Box0031.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0031.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0031,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0031.signs i (model_relativeHlawka330Band2Box0031.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0031 p (17/5 : ℝ) (109/32:ℚ) (109/77:ℚ) supportGridRelative109d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative109d32n64,support_relativeHlawka330Band2Box0031,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0031 valid_relativeHlawka330Band2Box0031
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(109/32 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0030 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0031 p ha hb X h he ht

#print axioms solution
