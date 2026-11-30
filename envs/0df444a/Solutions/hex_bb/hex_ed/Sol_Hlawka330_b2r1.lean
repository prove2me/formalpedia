-- Prove2me | solution 1 for Hlawka330.b2r1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:28:25.485667+00:00
-- url     : https://prove2.me/submissions/9eb9c937-60ce-4871-bef1-2f594ddf3a51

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
private def cap_relativeHlawka330Band2Box0010_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(200000000049/200000000000:ℚ),(18949/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0010_0_valid : cap_relativeHlawka330Band2Box0010_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0010_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0010_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0010_1_valid : cap_relativeHlawka330Band2Box0010_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0010_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0010_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998987024611/5000000000000:ℚ),(362051/100000000:ℚ),(199963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0010_2_valid : cap_relativeHlawka330Band2Box0010_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0010_2) (p:=(17/5:ℚ)) (caps:=![⟨(201340929/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(201340929/2500000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0010_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(39971/20000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0010_3_valid : cap_relativeHlawka330Band2Box0010_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0010_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0010_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(39971/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0010_4_valid : cap_relativeHlawka330Band2Box0010_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0010_4) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0010_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(7999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0010_5_valid : cap_relativeHlawka330Band2Box0010_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0010_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0010_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(525917/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0010_6_valid : cap_relativeHlawka330Band2Box0010_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0010_6) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0010_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0010_7_valid : cap_relativeHlawka330Band2Box0010_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0010_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0010_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(525917/50000000:ℚ),(1904949/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0010_8_valid : cap_relativeHlawka330Band2Box0010_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0010_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1700294069/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0010_9 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0010_9_valid : cap_relativeHlawka330Band2Box0010_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0010_9) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0010 : ChartReplay 64 95 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative109d32n64 (by decide) (109/77:ℚ) 66895181379257791158904211411650811866269692602771953937918984559574460124245452036728215712153658976486236247708377671652046329983620194007897158194474564399845117143073709955880289740089403118897644501300216696627357833489612780847379795135272825574089982814884945036318969848087163496081454113303597657260902816028541044412790436932117637141961021274383649060873666551758268712727104559403251700774182652570724618470046552729558131183350382881134668598297780157306961957780694411184554954098258384701541219107853425043694998236342161889316704624220313921194426792014598146855587349768600045259887792668584501824703314803255996304895308257612319554355944124133449238760153161521925770742301721604766537983041685077467704714314169056102012151600516181038581341133437019829804745809965801455655509316035379782740420813464893835681370137563859462285302080461890286427822418687395748314219572260987249773882928994332239111388102634835889682655198285314731449998823745402303511547378958463069904736505834415722598260755101329595598942966627181354321325776286514270445436561554508712910572300361131613730151223911782996187113268240011312136347052211820910359689078928115388268752812827740304765000705459426762380695361458291376221210728771693194255720198195096806246750106272241301133515175790938887302532950618810902785773773807563445989765838900296762029878332034383064636771136252418206486747822495478354057725901488992589652760892278273723696996606402044911337533131462521534214569695208968191000915174224274284687472404296111234192029997689786620404223144656166437965129126078412830968337619364405789089390771664637718056814712001076307373792832637310184620084255384471653952217518550554640985237128194868267941164355214332401797924618910146152640225714353570044653189504341983421218733570316923417296691752080594163761469150969447584665867997960265970069590049296340424721904718695222180705974067623564783052477306610132514609924109612369387677755030309435750548096218664292412494237825111799035199074005183862702759960234947806135003573056505729881005079410114025939461660441751495774099782194435087464736746910805591130286715458178795741560788515950840984231121923199318616865736835123056619911024027113912317397179999214258195414034086057293510763062701391981774989637085825167073798368852846138235781831963904317977916169801843604207747717462411517579158756938507072534584609493146172529034284225430105051578261298931483371185349862181685344582535312762 j.val
  caps := ![cap_relativeHlawka330Band2Box0010_0,cap_relativeHlawka330Band2Box0010_1,cap_relativeHlawka330Band2Box0010_2,cap_relativeHlawka330Band2Box0010_3,cap_relativeHlawka330Band2Box0010_4,cap_relativeHlawka330Band2Box0010_5,cap_relativeHlawka330Band2Box0010_6,cap_relativeHlawka330Band2Box0010_7,cap_relativeHlawka330Band2Box0010_8,cap_relativeHlawka330Band2Box0010_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0010_0 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3832609793615363841147305528948298577527057461574274370234265979513463250232287970991582199393311211817213159667615721759527632963958696968906444564369556057888413905772809523745568497238752763503799708978628605586269306973927576681302992733253761 (-220713712566762927/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_1 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3832956790835187113667091740905534960014490133511274713994326276200160267284240775171265047488147141136705120431858669992467232385865935785853267812659789449838826719378666115944089874769434447954955056508652915659535737743265289426739508819722498 (-6897927862413909/1562500000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_2 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3833532115455473886818707312768528390895694209866549119572413065721072584027891487370674455792112294179825301597092726098103584470413859094674341782121441922002752937882143498813284971863805952238820100137763007862199130911424642188157165113901314 (-220766824659960189/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_3 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3828268785984901946976086210531923047155676980212150346433238706312889963651314833580853778729445450160307697378170569745932286916114647783216074135928031251135252207248169480552258903671884877899080522880541026051733348370280761535368603106738433 (-110231858148483387/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_4 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3832423297586694398958764449421709906049217249927715790137843774355384231928209761406757218742276017912411623944436834618226415780353689083357670061815839653123216059141248949127118114938484419929747028643534747902158685385962340140642335741903105 (-44140593699606441/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_5 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3828126491598781966102128661280987389474677987022165189702815876760229297653604870804117103921264959156953614846085792668337793678868971026714676831073288119133305377251872661852035843137382240944267619789301749163805932743199852985856247085859073 (-110227761825131679/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_6 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3832605027026921336122945419657869114957482671094777598965347463317925352772971126957504398724431351427016130856954888984193149717350107141753865824423103127856320003487459089257515101723858300664007212395484121890459339713522629736083792609898624 (-110356718272401951/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_7 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3831884490764200136971230754357065435271777708080316029566601270090765742977688506523462724124037465738591326596483227935374815192197781902651152494967678642491449254597391661806996995827744367508757814109156040147620442259831390651606733954199680 (-55167984816555261/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_8 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3829710483636698552458511115208054396727992374140890584851273481903197112219041195522649383796432429210091878956349773522186149202798883426983580903185474799154274220368512721446460019271946785573218767616052364767093192969794013971078422799515908 (-220546741739314851/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_9 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3833511382098096463039428459362800668326937430452811411227840730185356753988901017639053034918643446937197198805552376793889333243790029769307575818063136498758048709439998810528248537400796244207494755865952317309839772261389149067397518585168133 (-220765628517011553/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_10 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3832894200059084771425572019977516057657282879391128141999962078985630713404368374037739182959581868473322763156027729744579835245178748598081871979251443783509086321232508332194253172494204224538663770550504612031765327116665016156468525709852933 (-220730089213136223/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_11 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3832352371792550260179828764979554012946166493416821332896595147724045383993734494872513544868916203618455080014551144578711221595164222947542669206163144615066191390284330600625204157999745294901346172571726257591592089033903985368642265425305730 (-110349441011828757/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_12 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3831524131468579384173958816872032394484847945820923017002224338199895961669925981183358545575377687789270260529895467515590685307492360134519085143757357480668882332430648997911220897468121215001727341612011207332651966782519122013833475575476354 (-6895349669121753/1562500000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_13 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3828354219919823604955926542322259524107158911580263671635158965134457720310108643590696681801519110772259767940187992389310451896096771105694561440572122336279709392615048952676558286824373321372610647046110342290934322074930837429720132278399106 (-220468633860615213/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0010_14 : ReplayLeaf 95 10 := (decodeReplayLeaf 16 3830833731505462618136027255118813005091210654792107731045231407394354524061719452640616087607417641965137173755908225946345451842611000247109839623925189491004929081845944130084166053382347743245405875957924334947413708585845592440628409298501762 (-220611426509262753/50000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0010 : ChartTree 95 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band2Box0010_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band2Box0010_1)
                  (.leaf leaf_relativeHlawka330Band2Box0010_2)))
              (.leaf leaf_relativeHlawka330Band2Box0010_3))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band2Box0010_4)
              (.leaf leaf_relativeHlawka330Band2Box0010_5)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0010_6)
              (.leaf leaf_relativeHlawka330Band2Box0010_7))
            (.leaf leaf_relativeHlawka330Band2Box0010_8)))
        (.leaf leaf_relativeHlawka330Band2Box0010_9))
      (.leaf leaf_relativeHlawka330Band2Box0010_10))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0010_11)
          (.leaf leaf_relativeHlawka330Band2Box0010_12))
        (.leaf leaf_relativeHlawka330Band2Box0010_13))
      (.leaf leaf_relativeHlawka330Band2Box0010_14))

private def supportIndex_relativeHlawka330Band2Box0010 {n : ℕ} (start : ℕ) (h : start+n≤95)
    (j : Fin n) : Fin 95 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0010_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0010.support (supportIndex_relativeHlawka330Band2Box0010 0 (by decide) j)).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0010_through95 : ∀ j : Fin 31, ((model_relativeHlawka330Band2Box0010.support (supportIndex_relativeHlawka330Band2Box0010 64 (by decide) j)).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0010 : ∀ j, ((model_relativeHlawka330Band2Box0010.support j).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0010 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0010_through64 a
    rwa [hEq] at hValid
  by_cases ht95 : j.val<95
  · let a : Fin 31 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0010 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0010_through95 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0010_0_valid : leaf_relativeHlawka330Band2Box0010_0.Valid model_relativeHlawka330Band2Box0010 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0010_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_1_valid : leaf_relativeHlawka330Band2Box0010_1.Valid model_relativeHlawka330Band2Box0010 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0010_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_2_valid : leaf_relativeHlawka330Band2Box0010_2.Valid model_relativeHlawka330Band2Box0010 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0010_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_3_valid : leaf_relativeHlawka330Band2Box0010_3.Valid model_relativeHlawka330Band2Box0010 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0010_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_4_valid : leaf_relativeHlawka330Band2Box0010_4.Valid model_relativeHlawka330Band2Box0010 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band2Box0010_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_5_valid : leaf_relativeHlawka330Band2Box0010_5.Valid model_relativeHlawka330Band2Box0010 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0010_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_6_valid : leaf_relativeHlawka330Band2Box0010_6.Valid model_relativeHlawka330Band2Box0010 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0010_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_7_valid : leaf_relativeHlawka330Band2Box0010_7.Valid model_relativeHlawka330Band2Box0010 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0010_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_8_valid : leaf_relativeHlawka330Band2Box0010_8.Valid model_relativeHlawka330Band2Box0010 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0010_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_9_valid : leaf_relativeHlawka330Band2Box0010_9.Valid model_relativeHlawka330Band2Box0010 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0010_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_10_valid : leaf_relativeHlawka330Band2Box0010_10.Valid model_relativeHlawka330Band2Box0010 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0010_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_11_valid : leaf_relativeHlawka330Band2Box0010_11.Valid model_relativeHlawka330Band2Box0010 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0010_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_12_valid : leaf_relativeHlawka330Band2Box0010_12.Valid model_relativeHlawka330Band2Box0010 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0010_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_13_valid : leaf_relativeHlawka330Band2Box0010_13.Valid model_relativeHlawka330Band2Box0010 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0010_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0010_14_valid : leaf_relativeHlawka330Band2Box0010_14.Valid model_relativeHlawka330Band2Box0010 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0010) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0010_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0010 : tree_relativeHlawka330Band2Box0010.Valid model_relativeHlawka330Band2Box0010 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0010_0_valid,⟨leaf_relativeHlawka330Band2Box0010_1_valid,leaf_relativeHlawka330Band2Box0010_2_valid⟩⟩,leaf_relativeHlawka330Band2Box0010_3_valid⟩,⟨leaf_relativeHlawka330Band2Box0010_4_valid,leaf_relativeHlawka330Band2Box0010_5_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0010_6_valid,leaf_relativeHlawka330Band2Box0010_7_valid⟩,leaf_relativeHlawka330Band2Box0010_8_valid⟩⟩,leaf_relativeHlawka330Band2Box0010_9_valid⟩,leaf_relativeHlawka330Band2Box0010_10_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0010_11_valid,leaf_relativeHlawka330Band2Box0010_12_valid⟩,leaf_relativeHlawka330Band2Box0010_13_valid⟩,leaf_relativeHlawka330Band2Box0010_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0010 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(109/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0010.orders model_relativeHlawka330Band2Box0010.signs := by
    simpa only [model_relativeHlawka330Band2Box0010,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0010.orders model_relativeHlawka330Band2Box0010.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0010.orders model_relativeHlawka330Band2Box0010.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0010.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0010_0_valid
    · exact cap_relativeHlawka330Band2Box0010_1_valid
    · exact cap_relativeHlawka330Band2Box0010_2_valid
    · exact cap_relativeHlawka330Band2Box0010_3_valid
    · exact cap_relativeHlawka330Band2Box0010_4_valid
    · exact cap_relativeHlawka330Band2Box0010_5_valid
    · exact cap_relativeHlawka330Band2Box0010_6_valid
    · exact cap_relativeHlawka330Band2Box0010_7_valid
    · exact cap_relativeHlawka330Band2Box0010_8_valid
    · exact cap_relativeHlawka330Band2Box0010_9_valid
  have hExtra : model_relativeHlawka330Band2Box0010.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0010.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0010,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0010.signs i (model_relativeHlawka330Band2Box0010.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0010 p (17/5 : ℝ) (109/32:ℚ) (109/77:ℚ) supportGridRelative109d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative109d32n64,support_relativeHlawka330Band2Box0010,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0010 valid_relativeHlawka330Band2Box0010
private def model_relativeHlawka330Band2Box0011 : ChartReplay 64 56 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative109d32n64 (by decide) (109/77:ℚ) 3249736074581463737586004726414071172974293251758351463637964686252555841129592371696691170699585900678644625312731088571858108750980930619464889679768227302182951077879335300204370927032925277553644019006574010850334000175002684216278082484729445728140780755050215315884923031987460221509045626133685266497327053502008043251398349094652713249897957981340687640857502789182635370303900074425913504272022023271661587777932405802700608250559336308158823707962839940779849002725617215419852793484548498202247830115335586709705337161822562617482282006296449753188418058502846950644476969480441154913962701818897317039580891262163521680859045718054524713785515384882385341542648039135137112009611350301448955424546926032715270288049359146750513236507587404613769704174934690913697685031687050678140081314475618024079048714019886537697769846628375187394811220031672733619526181860376667928397200323040557027116092337423278474546723424882153215585532134957260175799006246167370060242175228437841796102540593936224700765812414635304471780652929931989066906585081830220185717307505627841106196634198278762302768628369769229040297126068101523261700598074870365162035328296405036045290571914969286923723578596189650543255585769652745110373110054614298380906301904745192680003330956440632374039361502192249910573831855834208693378998272225137933661708264046183991619378067729140624226158156754479124909668784734935132720890998319651529449627794510728003741844388 j.val
  caps := ![cap_relativeHlawka330Band2Box0010_1,cap_relativeHlawka330Band2Box0010_4,cap_relativeHlawka330Band2Box0010_5,cap_relativeHlawka330Band2Box0010_3,cap_relativeHlawka330Band2Box0010_9,cap_relativeHlawka330Band2Box0010_8,cap_relativeHlawka330Band2Box0010_7,cap_relativeHlawka330Band2Box0010_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0011_0 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3833584131177437218548962095711310730315012226673858155647762187604366287976004450746245701059578141843832815662827723022508616093472872363408619046443229658508001266180636157466575188472781414571218316939814276638299824461668944152829853989011712 (-220769817816061359/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0011_1 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3828809754702700916333981315323579199360771859171083809057642554245268226978473545921989384395463043453124509614167251911217620513394499260507456676921001511517958176976282573264912118458553535612798414923772717081098973602724285775693264354476288 (-220494874646630373/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0011_2 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3833273495473817376585566962264584799275979249568150800580725285646915739386651159375047311543518650958138927203212762565127969295152605427266250493516480967159272374420671353223117497206827050292705977500189628894718440551328490066137009335238912 (-220751931718934943/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0011_3 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3832209660655528142359924393173334672204933108762087258935481058083231188219874634877864358700131126408911209789399613919601943752468949264559294722203520882104704139485175619659711209061082419279221392824267614143849717329076466692382219867754626 (-55172666001000789/12500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0011_4 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3832263030817922637391329252052026430820812706777949163475734386879654003918491091171324733735443925662439066519095359651544174371607264737094848440316881055005115654835763630571012487078154289551012178161132796045518795658912859782973561551388932 (-220693736232835749/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0011_5 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3831266891974285838532658442702567113325517518445071872932119257725065637668771426596268932099599665251731250301166607645767088753648120915980996170527190331059156177368711252840708707858658524637396608392284703706230804477017431021271564122194049 (-22063637136976191/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0011_6 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3833427380744401371462134541969708393156300793286052738856175988267274346267054172473561356402389698031114765232431849463588887302592151264214149932202443813425943332297345041245399072592177204121516839938611183060382156881766928534259292963188864 (-220760790669306831/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0011_7 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3831820363219145958521645939361265125586962892440177226002430077787658313554972329024020765733683091737466314717430548618986385096319248275063401458962562278612620425364377509692730526658171656743209562057096330284749115063890308312841899646406784 (-110334122523351369/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0011_8 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3830727512119301128239659553851337908156914827617802586827223770931601224698400814126565786602648747805499243562614501496616185163746345302371638510271210478525555984988940861772814379414627801650684264312222667425499507607875835994745518695280768 (-44121061736847909/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0011_9 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3832027488417467664657193717796930497370213348715899900100660311449674183140326981372827380879219288994296140749999041248133959585523768405801061325935914225255984833289402598140461811325737934816078194061659325190036190832770194713671048227242112 (-55170043255210947/12500000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0011 : ChartTree 56 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0011_0)
              (.leaf leaf_relativeHlawka330Band2Box0011_1))
            (.leaf leaf_relativeHlawka330Band2Box0011_2))
          (.leaf leaf_relativeHlawka330Band2Box0011_3))
        (.leaf leaf_relativeHlawka330Band2Box0011_4))
      (.leaf leaf_relativeHlawka330Band2Box0011_5))
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band2Box0011_6)
          (.leaf leaf_relativeHlawka330Band2Box0011_7))
        (.leaf leaf_relativeHlawka330Band2Box0011_8))
      (.leaf leaf_relativeHlawka330Band2Box0011_9))

private theorem support_relativeHlawka330Band2Box0011 : ∀ j, ((model_relativeHlawka330Band2Box0011.support j).witness).Valid supportGridRelative109d32n64 (109/77:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0011_0_valid : leaf_relativeHlawka330Band2Box0011_0.Valid model_relativeHlawka330Band2Box0011 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0011) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0011_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0011_1_valid : leaf_relativeHlawka330Band2Box0011_1.Valid model_relativeHlawka330Band2Box0011 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0011) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0011_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0011_2_valid : leaf_relativeHlawka330Band2Box0011_2.Valid model_relativeHlawka330Band2Box0011 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0011) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0011_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0011_3_valid : leaf_relativeHlawka330Band2Box0011_3.Valid model_relativeHlawka330Band2Box0011 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0011) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0011_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0011_4_valid : leaf_relativeHlawka330Band2Box0011_4.Valid model_relativeHlawka330Band2Box0011 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0011) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0011_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0011_5_valid : leaf_relativeHlawka330Band2Box0011_5.Valid model_relativeHlawka330Band2Box0011 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0011) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0011_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0011_6_valid : leaf_relativeHlawka330Band2Box0011_6.Valid model_relativeHlawka330Band2Box0011 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0011) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0011_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0011_7_valid : leaf_relativeHlawka330Band2Box0011_7.Valid model_relativeHlawka330Band2Box0011 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0011) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0011_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0011_8_valid : leaf_relativeHlawka330Band2Box0011_8.Valid model_relativeHlawka330Band2Box0011 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0011) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0011_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0011_9_valid : leaf_relativeHlawka330Band2Box0011_9.Valid model_relativeHlawka330Band2Box0011 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0011) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0011_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0011 : tree_relativeHlawka330Band2Box0011.Valid model_relativeHlawka330Band2Box0011 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0011_0_valid,leaf_relativeHlawka330Band2Box0011_1_valid⟩,leaf_relativeHlawka330Band2Box0011_2_valid⟩,leaf_relativeHlawka330Band2Box0011_3_valid⟩,leaf_relativeHlawka330Band2Box0011_4_valid⟩,leaf_relativeHlawka330Band2Box0011_5_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0011_6_valid,leaf_relativeHlawka330Band2Box0011_7_valid⟩,leaf_relativeHlawka330Band2Box0011_8_valid⟩,leaf_relativeHlawka330Band2Box0011_9_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0011 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(109/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0011.orders model_relativeHlawka330Band2Box0011.signs := by
    simpa only [model_relativeHlawka330Band2Box0011,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0011.orders model_relativeHlawka330Band2Box0011.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0011.orders model_relativeHlawka330Band2Box0011.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0011.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0010_1_valid
    · exact cap_relativeHlawka330Band2Box0010_4_valid
    · exact cap_relativeHlawka330Band2Box0010_5_valid
    · exact cap_relativeHlawka330Band2Box0010_3_valid
    · exact cap_relativeHlawka330Band2Box0010_9_valid
    · exact cap_relativeHlawka330Band2Box0010_8_valid
    · exact cap_relativeHlawka330Band2Box0010_7_valid
    · exact cap_relativeHlawka330Band2Box0010_6_valid
  have hExtra : model_relativeHlawka330Band2Box0011.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0011.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0011,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0011.signs i (model_relativeHlawka330Band2Box0011.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0011 p (17/5 : ℝ) (109/32:ℚ) (109/77:ℚ) supportGridRelative109d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative109d32n64,support_relativeHlawka330Band2Box0011,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0011 valid_relativeHlawka330Band2Box0011
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(109/32 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0010 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0011 p ha hb X h he ht

#print axioms solution
