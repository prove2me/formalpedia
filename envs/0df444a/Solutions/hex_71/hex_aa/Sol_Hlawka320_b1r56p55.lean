-- Prove2me | solution 1 for Hlawka320.b1r56p55
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:45:39.935136+00:00
-- url     : https://prove2.me/submissions/a84325bf-5b47-4283-ac75-36060214beb8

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

def gridExponentsRelative2101d640n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112540099630, 10112540099633), (10225463013726, 10225463013729), (10338767084693, 10338767084696),
  (10452450674731, 10452450674734), (10566512165458, 10566512165461), (10680949957525, 10680949957528), (10795762470259, 10795762470262),
  (10910948141307, 10910948141310), (11026505426286, 11026505426289), (11142432798451, 11142432798454), (11258728748365, 11258728748368),
  (11375391783580, 11375391783583), (11492420428325, 11492420428328), (11609813223202, 11609813223205), (11727568724892, 11727568724895),
  (11845685505867, 11845685505870), (11964162154104, 11964162154107), (12082997272817, 12082997272820), (12202189480183, 12202189480186),
  (12321737409086, 12321737409089), (12441639706858, 12441639706861), (12561895035034, 12561895035037), (12682502069105, 12682502069108),
  (12803459498285, 12803459498288), (12924766025276, 12924766025279), (13046420366044, 13046420366047), (13168421249595, 13168421249598),
  (13290767417765, 13290767417768), (13413457625001, 13413457625004), (13536490638163, 13536490638166), (13659865236316, 13659865236319),
  (13783580210537, 13783580210540), (13907634363721, 13907634363724), (14032026510392, 14032026510395), (14156755476522, 14156755476525),
  (14281820099345, 14281820099348), (14407219227186, 14407219227189), (14532951719288, 14532951719291), (14659016445639, 14659016445642),
  (14785412286814, 14785412286817), (14912138133806, 14912138133809), (15039192887873, 15039192887876), (15166575460381, 15166575460384),
  (15294284772653, 15294284772656), (15422319755819, 15422319755822), (15550679350673, 15550679350676), (15679362507528, 15679362507531),
  (15808368186080, 15808368186083), (15937695355267, 15937695355270), (16067342993139, 16067342993142), (16197310086721, 16197310086724),
  (16327595631893, 16327595631896), (16458198633256, 16458198633259), (16589118104012, 16589118104015), (16720353065842, 16720353065845),
  (16851902548787, 16851902548790), (16983765591133, 16983765591136), (17115941239294, 17115941239297), (17248428547703, 17248428547706),
  (17381226578699, 17381226578702), (17514334402421, 17514334402424), (17647751096700, 17647751096703), (17781475746960, 17781475746963),
  (17915507446111, 17915507446114), (18049845294450, 18049845294453), (18184488399565, 18184488399568), (18319435876237, 18319435876240),
  (18454686846346, 18454686846349), (18590240438776, 18590240438779), (18726095789328, 18726095789331), (18862252040627, 18862252040630),
  (18998708342033, 18998708342036), (19135463849560, 19135463849563), (19272517725785, 19272517725788), (19409869139769, 19409869139772),
  (19547517266974, 19547517266977), (19685461289180, 19685461289183), (19823700394410, 19823700394413), (19962233776847, 19962233776850),
  (20101060636766, 20101060636769), (20240180180449, 20240180180452), (20379591620119, 20379591620122), (20519294173863, 20519294173866),
  (20659287065563, 20659287065566), (20799569524825, 20799569524828), (20940140786911, 20940140786914), (21081000092668, 21081000092671),
  (21222146688467, 21222146688470), (21363579826133, 21363579826136), (21505298762880, 21505298762883), (21647302761252, 21647302761255),
  (21789591089056, 21789591089059), (21932163019305, 21932163019308), (22075017830153, 22075017830156), (22218154804838, 22218154804841),
  (22361573231624, 22361573231627), (22505272403744, 22505272403747), (22649251619340, 22649251619343), (22793510181410, 22793510181413),
  (22938047397754, 22938047397757), (23082862580917, 23082862580920), (23227955048138, 23227955048141), (23373324121298, 23373324121301),
  (23518969126866, 23518969126869), (23664889395852, 23664889395855), (23811084263752, 23811084263755), (23957553070504, 23957553070507),
  (24104295160438, 24104295160441), (24251309882224, 24251309882227), (24398596588833, 24398596588836), (24546154637482, 24546154637485),
  (24693983389597, 24693983389600), (24842082210760, 24842082210763), (24990450470670, 24990450470673), (25139087543099, 25139087543102),
  (25287992805846, 25287992805849), (25437165640698, 25437165640701), (25586605433386, 25586605433389), (25736311573544, 25736311573547),
  (25886283454672, 25886283454675), (26036520474090, 26036520474093), (26187022032904, 26187022032907), (26337787535964, 26337787535967),
  (26488816391827, 26488816391830), (26640108012720, 26640108012723), (26791661814501, 26791661814504), (26943477216623, 26943477216626),
  (27095553642099, 27095553642102)
]

def supportGridRelative2101d640n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative2101d640n128[i.val]!⟩

theorem supportGridValidRelative2101d640n128 : supportGridRelative2101d640n128.Valid (2101/1461:ℚ) (2101/1461:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (105/32 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (94085906633/400000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (10154204147/62500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (494085906633/400000000000 : ℝ) ^ (105/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(494085906633/400000000000:ℚ)) (y:=(2:ℚ)) (p:=(105/32:ℚ)) ⟨494085906633, 400000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2795364065869/2000000000000 : ℝ) ^ (105/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2795364065869/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(105/32:ℚ)) ⟨2795364065869, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (105/32 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32545027/27300000:ℚ),(10198753/4550000:ℚ),(71317/100000:ℚ),(94085906633/400000000000:ℚ),(10154204147/62500000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560550_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26523/10000000:ℚ),(26523/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560550_0_valid : cap_relativeHlawka320Band1BoxCap560550_0.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560550_0) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560550_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1246813056791/1250000000000:ℚ),(265029/100000000:ℚ),(1152437/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560550_1_valid : cap_relativeHlawka320Band1BoxCap560550_1.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560550_1) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560550_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26523/10000000:ℚ),(321263/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560550_2_valid : cap_relativeHlawka320Band1BoxCap560550_2.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560550_2) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560550_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1994900892083/2000000000000:ℚ),(1152437/50000000:ℚ),(256817/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560550_3_valid : cap_relativeHlawka320Band1BoxCap560550_3.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560550_3) (p:=(105/32:ℚ)) (caps:=![⟨(5441341517/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560550_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(321263/25000000:ℚ),(321263/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560550_4_valid : cap_relativeHlawka320Band1BoxCap560550_4.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560550_4) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560550_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(321263/25000000:ℚ),(26523/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560550_5_valid : cap_relativeHlawka320Band1BoxCap560550_5.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560550_5) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560550_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1246813056791/1250000000000:ℚ),(1152437/50000000:ℚ),(265029/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560550_6_valid : cap_relativeHlawka320Band1BoxCap560550_6.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560550_6) (p:=(105/32:ℚ)) (caps:=![⟨(5441341517/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560550_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1994900892083/2000000000000:ℚ),(256817/20000000:ℚ),(1152437/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560550_7_valid : cap_relativeHlawka320Band1BoxCap560550_7.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560550_7) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(21160242921/2000000000000:ℚ),(21160242921/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560550 : ChartReplay 128 56 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2101d640n128 (by decide) (2101/1461:ℚ) 3249967650098148884797335390183735349663087476188021066743208311899427315023005982287180619545351126948950138642039403515183830335373341914007072457657172124818820794226600915990194381112981783444086422833491334307732805163138721713054197536792349759432112124828650561093966909692998104688007729371147581611137003015704475288744981386284145488524258471408110277858764248254198169588580353483490866713978000848168325429678589297398292074597534665579134097574391126648787763204072586920370237512651947490541130892307796201271301618069818668767185016285131616310008529306312443963560485581532122484155804108190395322904691170437422257439000695087977742006395100354351492536106650948760245643815544752418265577992620123415873074309036471651421681702495808390753273337001778214162975069853332212980084881043320113546826152862957219936817795146663635127216789294690723338157786826327605614546870890431622155398337196517605079359144447511564885864379806592478140964418329588718168603939516117002767724458646543041409742858963400249217643490127655077042841517908663393094380805576642825468139970299223215691858060000559889945283618646133891782090156136590328523272916069853721110783808320843090308499771061734613380936916979713496643270578628492514314472545335215619143101919261719422510112156564195166209521938748245243655242472185182858197820506886865665191243688995375546763776703969681216705702698569376289627736327348461495008170079678115858407984565305 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560550_0,cap_relativeHlawka320Band1BoxCap560550_1,cap_relativeHlawka320Band1BoxCap560550_2,cap_relativeHlawka320Band1BoxCap560550_3,cap_relativeHlawka320Band1BoxCap560550_4,cap_relativeHlawka320Band1BoxCap560550_5,cap_relativeHlawka320Band1BoxCap560550_6,cap_relativeHlawka320Band1BoxCap560550_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560550_0 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3605469612284214288928083953156297433922819612034779903789856556775630867865358319148304714725018034572410970856686924713648698296341537073445259525195177895912539276737047500387084557646671911676400103441287801987617004523649630520717250389905664 (-188946101027746946723031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560550_1 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3598993824204907663477438413537312278562621883058055327943238983445486540601570385580041493695014591087172487299537637043879859517852261954458605733838362707401148855376582747368495896417804608939077420311915025786434165208257451872143706127634688 (-188606733406767290022873/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560550_2 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3601767275411152662774006718162933369205948245761797577275754386008802008343887045293337021827861184571680246647854206990404579562890933117862574614829152296823410405719217502157452758976023961265032932052781050674897913340495051906627044787654912 (-23594010001553888166021/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560550_3 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3603596968152762077848812234236414473494968134932128834659109367149972082740173083369851780131595331142824392082669220909340014020727260871519235136922862598462677121528830373455989929480319809405707567693883389294868537051943671527292372161380482 (-23605995819025025633979/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560550_4 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3604023799217260431262039628714539101416914906891166785151175171331424326803385554450307805458947765247395687013578131411814856788681328203124896806417313206006878814724455462371320527067295365304653145711186272998386274202930515697175392350671106 (-188870332699785961973031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560550_5 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3605208804360322255290783556848362955692157427109239372451136208700183924290516784480994728287733086941443130327599508450988264351837043874411856226035726434524253031525328253490468525407679335164807938321541126999193738920100311777479338099773698 (-188932433582011512323031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560550_6 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3605478911038716429845023192430959240412273433925693800615208251480268413205896119819831215095027629751384294465783137333873147083717115934045945696454863784278627658149577090314809580433654736303610354057937340976067023206545629041235519545155712 (-1476145212386002194993/355468750000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560550_7 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3602278550627179532828639931657271726719320880960659167753600187340840547602109399068348139771634624209500695494437459589121214733719453413572686967900250921842138616193866422935907482198139187185826309763291029689660496916538924820283295629766784 (-188778870630811008023031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560550_8 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3601925484472344584594577374192150617526872292512511981001815253004820985470818733208481721057226819879918579759857554952510324531209876614860027823692035600576792578146927630656861484844255009243221619888483815397956122528173845060164035452899587 (-18876036883088475753573/4550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560550_9 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3604740350299481405953965587943818095031793474989035084447990304578463893378640289617377455370870710527094391166904810351644399981917888220615357199345995794485723822350565338072865059312756034773834848901571858831550025690423057032694821457088640 (-1475842837021521792507/355468750000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560550 : ChartTree 56 8 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560550_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560550_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560550_2))
          (.leaf leaf_relativeHlawka320Band1BoxCap560550_3))
        (.leaf leaf_relativeHlawka320Band1BoxCap560550_4))
      (.leaf leaf_relativeHlawka320Band1BoxCap560550_5))
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560550_6)
          (.leaf leaf_relativeHlawka320Band1BoxCap560550_7))
        (.leaf leaf_relativeHlawka320Band1BoxCap560550_8))
      (.leaf leaf_relativeHlawka320Band1BoxCap560550_9))

private theorem support_relativeHlawka320Band1BoxCap560550 : ∀ j, ((model_relativeHlawka320Band1BoxCap560550.support j).witness).Valid supportGridRelative2101d640n128 (2101/1461:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap560550_0_valid : leaf_relativeHlawka320Band1BoxCap560550_0.Valid model_relativeHlawka320Band1BoxCap560550 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560550) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560550_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560550_1_valid : leaf_relativeHlawka320Band1BoxCap560550_1.Valid model_relativeHlawka320Band1BoxCap560550 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560550) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560550_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560550_2_valid : leaf_relativeHlawka320Band1BoxCap560550_2.Valid model_relativeHlawka320Band1BoxCap560550 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560550) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560550_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560550_3_valid : leaf_relativeHlawka320Band1BoxCap560550_3.Valid model_relativeHlawka320Band1BoxCap560550 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560550) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560550_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560550_4_valid : leaf_relativeHlawka320Band1BoxCap560550_4.Valid model_relativeHlawka320Band1BoxCap560550 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560550) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560550_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560550_5_valid : leaf_relativeHlawka320Band1BoxCap560550_5.Valid model_relativeHlawka320Band1BoxCap560550 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560550) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560550_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560550_6_valid : leaf_relativeHlawka320Band1BoxCap560550_6.Valid model_relativeHlawka320Band1BoxCap560550 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560550) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560550_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560550_7_valid : leaf_relativeHlawka320Band1BoxCap560550_7.Valid model_relativeHlawka320Band1BoxCap560550 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560550) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560550_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560550_8_valid : leaf_relativeHlawka320Band1BoxCap560550_8.Valid model_relativeHlawka320Band1BoxCap560550 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560550) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560550_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560550_9_valid : leaf_relativeHlawka320Band1BoxCap560550_9.Valid model_relativeHlawka320Band1BoxCap560550 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560550) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560550_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560550 : tree_relativeHlawka320Band1BoxCap560550.Valid model_relativeHlawka320Band1BoxCap560550 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560550_0_valid,leaf_relativeHlawka320Band1BoxCap560550_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560550_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560550_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560550_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560550_5_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560550_6_valid,leaf_relativeHlawka320Band1BoxCap560550_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560550_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560550_9_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560550 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(2101/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560550.orders model_relativeHlawka320Band1BoxCap560550.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560550,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560550.orders model_relativeHlawka320Band1BoxCap560550.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560550.orders model_relativeHlawka320Band1BoxCap560550.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560550.caps j).Valid (105/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560550_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560550.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560550.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560550,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560550.signs i (model_relativeHlawka320Band1BoxCap560550.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560550 p (105/32 : ℝ) (2101/640:ℚ) (2101/1461:ℚ) supportGridRelative2101d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2101d640n128,support_relativeHlawka320Band1BoxCap560550,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560550 valid_relativeHlawka320Band1BoxCap560550
private def cap_relativeHlawka320Band1BoxCap560551_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000563/2000000000000:ℚ),(54581/100000000:ℚ),(26523/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560551_0_valid : cap_relativeHlawka320Band1BoxCap560551_0.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560551_0) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(559694851/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(559694851/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560551_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999473379901/2000000000000:ℚ),(237939/50000000:ℚ),(265209/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560551_2_valid : cap_relativeHlawka320Band1BoxCap560551_2.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560551_2) (p:=(105/32:ℚ)) (caps:=![⟨(559694851/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(559694851/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560551 : ChartReplay 128 85 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2101d640n128 (by decide) (2101/1461:ℚ) 8516587992132968483682558187979604436541737845726803326141230851800916827101504292410121625912026864888660616655961825039138099358210022893080021519809373535303215470560413057822809703321808709415886011973458967520647785547964518194965982065363589911423684519559728590792918004746746745952398759926153226233280756399079526389235246465149592581570302570928973783011687364258857470966538886267755143519547032465141750820676416752530875022641817988133425093947564178667713909268157885411404753053081041205798554871052237211799719092132254172825792195726369933008610491476364700631169376312173499003364073879903348003281556990841110333134475711205953607345997832415502852713940609346640628954636231360251582253167026167517423110290624673096925261051890275828794747000753142574995645724115446723492537073277135584174606288055319673992027359608510794625071257991587367415683812921380663656829478944100018250522386143078378217338695870296133944263145690255901248673046267487342680374770088713385809166470019399675703301822574363385256351186346316403737949220514736873804449131124987027823391597964983865044971857056721108744274756337748766149245418345735594463057741607359419479924790734427346506290394979563837762354795739636527643697472868649742829827231798933076733495059223300402471764973504522623701340008375257636517960165770733288785649203873379044771759584323653670414182379325210473012317351690866746398470240353414021762164813915527033837778592131477958450249454276255013565241045899576521161761265677592622421797230787708393684254205569593241219552079428067309009915024586139348277847613184519918946947487764350909933297152165704463582794055081766853725890937525791139090121164577264395892931081385856975953744016557001874207505652185051162966866080408840830559252615020434264446651506949545539433081534925676148168664788488501973759318662401476813906613999737214194675663932275128681944043456848248209548220978787200612550797386923680259203438583592198170532319004663385844953897869816924780451414948808200273129468706509306495391178707393593167116470532840044990163323214961079590561065589419942906152813888963885699797968701395058083353372708924032594673305487410936082684088780321753484841388 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560551_0,cap_relativeHlawka320Band1BoxCap560550_0,cap_relativeHlawka320Band1BoxCap560551_2,cap_relativeHlawka320Band1BoxCap560550_1,cap_relativeHlawka320Band1BoxCap560550_2,cap_relativeHlawka320Band1BoxCap560550_6,cap_relativeHlawka320Band1BoxCap560550_5,cap_relativeHlawka320Band1BoxCap560550_3,cap_relativeHlawka320Band1BoxCap560550_4,cap_relativeHlawka320Band1BoxCap560550_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560551_0 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3605073047753977840835531275568200641442028874170804086949520810831954739869110197653830027363719153655492991276061331676031798411612016296642791004270403706698612611524068660816669220753899662838862043868752181919169141619765683869128136535814273 (-188925319331167812528327/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560551_1 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3605548508439359830040319934771377511947624498609296906389915242667889885877883839262454700268330938386828297720782860713857668627827860417460816834909931861847447117471167531644469234271006079333005563088712399766275632654279277601537842867114242 (-188950236606806381273031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560551_2 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3599887103716530817318779218178060297565665616275882665077783566870644204089498408623345954183646875053141455991325558825547504706876903422986514809893286207673628354731378459788636745660229052335792987085422920574068323561345572813628310030422273 (-3773070960028016301/910000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560551_3 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3605456432536937017942084217756992861329573989773663502596391046115973359056666786757859003578227565833114668447485597037197181850186764052666277360594064280827591899005749191461497479037217933390026641942360551835824800953696522810949387063169281 (-188945414915260270001199/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560551_4 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3604333653512938113642039237704188527927316361232979280272720252116649069344928947380867497401868842579623776498307403899166463779921487166808942579764283802268083247262388475619497542517501300726766015596621320188890853475019411038680613565370496 (-18888656988366809247423/4550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560551_5 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3603313733820953137388313833234261404758250683794403750155527430846302931423744135920628664608232426755161579696217836814830695693992121991084026059684152975068763529929482451134898285109581370795394715404691257132596008509496730225792275813863552 (-2950517536862313150099/710937500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560551_6 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3601320909148120009666353136253433629479458693984481445907613526442316379356353535151377917725829636017576155684327782522637881604727577534314829812935734545509330919039318564653423855990998012523714429719643364042447870752561539934908360130846848 (-11795542851872744090229/2843750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560551_7 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3603907187105479214581996316018181395889370680368451032053654863920878275671906186266199281291725005302787449803402510070264010934030971200265080613252765712043655220148434247131751248775020769288369185129655362847563035110184811805447546759844097 (-37772844364337189223573/9100000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560551_8 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3603793700625462932318551059457058923864951580190298207732592022467681468150980939525402130895109082750180036720749532291139786220273948755479761732371098553145301138531987624191305385377922800035005191878148826433038402643851036092796152422895877 (-188858274752709181823031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560551_9 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3604506605137291168941674000853253076758445213490857591645089005054813648837852645059818820638014644968160946372688331508265152160433822279686135379693458897375759856488683635295450442018886778553537677212909288585509714438057378734692098516226310 (-94447818771353328398031/22750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560551_10 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3605500451850966838089981337450223125678125894653483424886274893964402746675200660304774176207728858065319101584741891319861708738603149431345402787261713113074257998897157991140840839839422153898857674173901197154296181606646977046846721836007554 (-37789543521412355006427/9100000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560551_11 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3601740733588077799301296366459841846280974143882136451298101293776613684859465209805587609368763142792344959668740259395578848438891659583678805487735025610217352435822610534795296365848709380245638061104154856476309658812219769928532045853139074 (-37750137712554442473573/9100000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560551_12 : ReplayLeaf 85 10 := (decodeReplayLeaf 16 3602619010067226798350617432413811596859592575966154699616562514039363311012126563575379414145552990490273948126941724577603905094579757672367488617055074593144696073516281100395588646172531749435065877917727109790071661515887506148417460443332738 (-471991785492273981/113750000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560551 : ChartTree 85 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560551_0)
                (.leaf leaf_relativeHlawka320Band1BoxCap560551_1))
              (.leaf leaf_relativeHlawka320Band1BoxCap560551_2))
            (.leaf leaf_relativeHlawka320Band1BoxCap560551_3))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560551_4)
              (.leaf leaf_relativeHlawka320Band1BoxCap560551_5))
            (.leaf leaf_relativeHlawka320Band1BoxCap560551_6)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560551_7)
          (.leaf leaf_relativeHlawka320Band1BoxCap560551_8)))
      (.leaf leaf_relativeHlawka320Band1BoxCap560551_9))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_relativeHlawka320Band1BoxCap560551_10)
        (.leaf leaf_relativeHlawka320Band1BoxCap560551_11))
      (.leaf leaf_relativeHlawka320Band1BoxCap560551_12))

private def supportIndex_relativeHlawka320Band1BoxCap560551 {n : ℕ} (start : ℕ) (h : start+n≤85)
    (j : Fin n) : Fin 85 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560551_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560551.support (supportIndex_relativeHlawka320Band1BoxCap560551 0 (by decide) j)).witness).Valid supportGridRelative2101d640n128 (2101/1461:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560551_through85 : ∀ j : Fin 21, ((model_relativeHlawka320Band1BoxCap560551.support (supportIndex_relativeHlawka320Band1BoxCap560551 64 (by decide) j)).witness).Valid supportGridRelative2101d640n128 (2101/1461:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560551 : ∀ j, ((model_relativeHlawka320Band1BoxCap560551.support j).witness).Valid supportGridRelative2101d640n128 (2101/1461:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560551 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560551_through64 a
    rwa [hEq] at hValid
  by_cases ht85 : j.val<85
  · let a : Fin 21 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560551 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560551_through85 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560551_0_valid : leaf_relativeHlawka320Band1BoxCap560551_0.Valid model_relativeHlawka320Band1BoxCap560551 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560551_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560551_1_valid : leaf_relativeHlawka320Band1BoxCap560551_1.Valid model_relativeHlawka320Band1BoxCap560551 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560551_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560551_2_valid : leaf_relativeHlawka320Band1BoxCap560551_2.Valid model_relativeHlawka320Band1BoxCap560551 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560551_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560551_3_valid : leaf_relativeHlawka320Band1BoxCap560551_3.Valid model_relativeHlawka320Band1BoxCap560551 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560551_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560551_4_valid : leaf_relativeHlawka320Band1BoxCap560551_4.Valid model_relativeHlawka320Band1BoxCap560551 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560551_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560551_5_valid : leaf_relativeHlawka320Band1BoxCap560551_5.Valid model_relativeHlawka320Band1BoxCap560551 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560551_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560551_6_valid : leaf_relativeHlawka320Band1BoxCap560551_6.Valid model_relativeHlawka320Band1BoxCap560551 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560551_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560551_7_valid : leaf_relativeHlawka320Band1BoxCap560551_7.Valid model_relativeHlawka320Band1BoxCap560551 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560551_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560551_8_valid : leaf_relativeHlawka320Band1BoxCap560551_8.Valid model_relativeHlawka320Band1BoxCap560551 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560551_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560551_9_valid : leaf_relativeHlawka320Band1BoxCap560551_9.Valid model_relativeHlawka320Band1BoxCap560551 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560551_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560551_10_valid : leaf_relativeHlawka320Band1BoxCap560551_10.Valid model_relativeHlawka320Band1BoxCap560551 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560551_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560551_11_valid : leaf_relativeHlawka320Band1BoxCap560551_11.Valid model_relativeHlawka320Band1BoxCap560551 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560551_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560551_12_valid : leaf_relativeHlawka320Band1BoxCap560551_12.Valid model_relativeHlawka320Band1BoxCap560551 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560551) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560551_12 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560551 : tree_relativeHlawka320Band1BoxCap560551.Valid model_relativeHlawka320Band1BoxCap560551 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560551_0_valid,leaf_relativeHlawka320Band1BoxCap560551_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560551_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560551_3_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560551_4_valid,leaf_relativeHlawka320Band1BoxCap560551_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560551_6_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560551_7_valid,leaf_relativeHlawka320Band1BoxCap560551_8_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560551_9_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560551_10_valid,leaf_relativeHlawka320Band1BoxCap560551_11_valid⟩,leaf_relativeHlawka320Band1BoxCap560551_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560551 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(2101/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560551.orders model_relativeHlawka320Band1BoxCap560551.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560551,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560551.orders model_relativeHlawka320Band1BoxCap560551.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560551.orders model_relativeHlawka320Band1BoxCap560551.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560551.caps j).Valid (105/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560551_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560551_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560551.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560551.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560551,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560551.signs i (model_relativeHlawka320Band1BoxCap560551.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560551 p (105/32 : ℝ) (2101/640:ℚ) (2101/1461:ℚ) supportGridRelative2101d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2101d640n128,support_relativeHlawka320Band1BoxCap560551,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560551 valid_relativeHlawka320Band1BoxCap560551
private def model_relativeHlawka320Band1BoxCap560552 : ChartReplay 128 66 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2101d640n128 (by decide) (2101/1461:ℚ) 24868588281082409956505156318804177061046239446566886218368691907318650389333741947816313051950786535367006988339586505051914441225312384971987684951944136657197825629214818165990198298813458066865566480623048780552109340982961699197248612812917640403041845773293877194142086873117787305230662493336508365500940873268754444400774353219863673683061421727135004460760036540462222642886121715158496989068016049183430549876826411336809153667599752565367300275824076273900718067113608283658542288239570781435377355963292504547144424432996884764042576299438508624427830433948461492858451646193460718793518506053891895659694750154353601513562244662939352993605908738931770340780908251996007422525812007330518780939623179099584622721282915597655749228256872057089251522718311370001717518262048409546888661903642314502935204024575188485432096825251882524316175087661004925576498724370299093591467645455106829405199113352352353553651477282465472530158512188409017820591025353219469367791158535190657839958011564190023274602737978855475832849769996637571031655572768178539437796328605853250103658725938133693230061871537988337110601437726256994550292633881734990387248171617778452467136057968961111672877958932394804849821269428416752704639653108207774400662536059985220492867760488890754566189515892328714944756520612404031377939739298003414208357340040277734589496498329089021518890784889667057106688512892363626074668924988515270204510749415775238951527311516984387284599781047217147866902772812413966318609356014134730078475822372754594966709730162901519091635470289135839027433185984730416152420536401613577138489170102588825946596633998938696296597015508617240223424849519360382881766939439801612549672744960781792 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560551_0,cap_relativeHlawka320Band1BoxCap560550_0,cap_relativeHlawka320Band1BoxCap560551_2,cap_relativeHlawka320Band1BoxCap560550_1,cap_relativeHlawka320Band1BoxCap560550_6,cap_relativeHlawka320Band1BoxCap560550_2,cap_relativeHlawka320Band1BoxCap560550_5,cap_relativeHlawka320Band1BoxCap560550_3,cap_relativeHlawka320Band1BoxCap560550_7,cap_relativeHlawka320Band1BoxCap560550_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560552_0 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3605256261869294113354214282137800843151953515016311606350568144302795097892800602656340942776031785215525037811418482601772970374656949028004708691756704294376685577512871274892341098172712675875528806047599410773411916217152667852763271384912001 (-184506758441135746929/44433593750000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560552_1 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3605458333962928054201492954779420648357779206155291955800904534325825166289509869556583268280718871580906045960831043974830097051643102956469686096411326512315827445600105059406591620176338903921473888603148391099059524659201201540448844781752578 (-37789102413582356219931/9100000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560552_2 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3599503328229601277057564848177231565319799319781480824342467656757861739071371551872758612799851633623266001629616810821972191447711596555273033703177974346613323417071456843485609571173408557744948621715524327933939576356178920590664942282117377 (-188633434896007583076969/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560552_3 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3605219457555256217819999812889810769534595045281437432565502625786079550935260914790227214794603243283534376700863104325305460297524982649044510120238261893937758816472870237487404516750323866443352576866695387763812037845484877969135083972497665 (-94466496831874846523031/22750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560552_4 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3604190030733317771185558630123713517595427682499748516362783707692924600545466352868582852568705707672899522882591212929434905456897760023890928057668704764862770633090947338382801096914961417732787074182026689421091342115716706736965560076103810 (-23609880412829108372271/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560552_5 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3604973340100661062978670723802656691017518077307216918526571535535200254634957367970971775426473553758102621073602052044251424212642988873332537548712057412700198449460477054855096438213972957064651661286313137953589631056643408861148254717382917 (-94460046275833667301969/22750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560552_6 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3603219652304813965298663626917589892414219765384415708251930516763464924818050747001048720807167347445886528267286451196757512180446134720944210465822597257642528421679361895396993147237862712925239109223252058669928978088915032522821603243888901 (-188828190665242774378197/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560552_7 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3605531656074758150216296887202718565669316942894932797836252111611982103890372878103119712833053225143401038054803107346162201778109709530885475902481449364981958850853301190088801915847746533346398159724819134068475540638991096977216045299880064 (-188949352539604160826969/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560552_8 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3603882182051355661345565398081421774281192481705372971979177294601728209783496415458058439275814247196741625852352790221207332796348689361658857774678845353371430255573781585730219608282043032140051506304479513078418232795157618296662240200372352 (-188862910158352655639697/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560552_9 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3601768030772162095891715184741190263527868249168662263670173599266837678090186517469930813326511050836289444020425998242459025480358603895738057364935685204264207242585420064084105905518827188710349523073109232529994622348548550220273139503112320 (-11797007422391626399431/2843750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560552_10 : ReplayLeaf 66 10 := (decodeReplayLeaf 16 3604980659288378401322060878077956678917335600393803128026334940405345183945086163893921747984826036721904844866227593132418192890760827949836415951489648222933647234146790704031924630206862579193517237172658559174060460388495815806626176434262144 (-18892047542161053468573/4550000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560552 : ChartTree 66 10 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560552_0)
                (.leaf leaf_relativeHlawka320Band1BoxCap560552_1))
              (.leaf leaf_relativeHlawka320Band1BoxCap560552_2))
            (.leaf leaf_relativeHlawka320Band1BoxCap560552_3))
          (.leaf leaf_relativeHlawka320Band1BoxCap560552_4))
        (.leaf leaf_relativeHlawka320Band1BoxCap560552_5))
      (.leaf leaf_relativeHlawka320Band1BoxCap560552_6))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560552_7)
          (.leaf leaf_relativeHlawka320Band1BoxCap560552_8))
        (.leaf leaf_relativeHlawka320Band1BoxCap560552_9))
      (.leaf leaf_relativeHlawka320Band1BoxCap560552_10))

private def supportIndex_relativeHlawka320Band1BoxCap560552 {n : ℕ} (start : ℕ) (h : start+n≤66)
    (j : Fin n) : Fin 66 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560552_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560552.support (supportIndex_relativeHlawka320Band1BoxCap560552 0 (by decide) j)).witness).Valid supportGridRelative2101d640n128 (2101/1461:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560552_through66 : ∀ j : Fin 2, ((model_relativeHlawka320Band1BoxCap560552.support (supportIndex_relativeHlawka320Band1BoxCap560552 64 (by decide) j)).witness).Valid supportGridRelative2101d640n128 (2101/1461:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560552 : ∀ j, ((model_relativeHlawka320Band1BoxCap560552.support j).witness).Valid supportGridRelative2101d640n128 (2101/1461:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560552 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560552_through64 a
    rwa [hEq] at hValid
  by_cases ht66 : j.val<66
  · let a : Fin 2 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560552 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560552_through66 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560552_0_valid : leaf_relativeHlawka320Band1BoxCap560552_0.Valid model_relativeHlawka320Band1BoxCap560552 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560552) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560552_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560552_1_valid : leaf_relativeHlawka320Band1BoxCap560552_1.Valid model_relativeHlawka320Band1BoxCap560552 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560552) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560552_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560552_2_valid : leaf_relativeHlawka320Band1BoxCap560552_2.Valid model_relativeHlawka320Band1BoxCap560552 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560552) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560552_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560552_3_valid : leaf_relativeHlawka320Band1BoxCap560552_3.Valid model_relativeHlawka320Band1BoxCap560552 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560552) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560552_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560552_4_valid : leaf_relativeHlawka320Band1BoxCap560552_4.Valid model_relativeHlawka320Band1BoxCap560552 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560552) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560552_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560552_5_valid : leaf_relativeHlawka320Band1BoxCap560552_5.Valid model_relativeHlawka320Band1BoxCap560552 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560552) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560552_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560552_6_valid : leaf_relativeHlawka320Band1BoxCap560552_6.Valid model_relativeHlawka320Band1BoxCap560552 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560552) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560552_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560552_7_valid : leaf_relativeHlawka320Band1BoxCap560552_7.Valid model_relativeHlawka320Band1BoxCap560552 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560552) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560552_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560552_8_valid : leaf_relativeHlawka320Band1BoxCap560552_8.Valid model_relativeHlawka320Band1BoxCap560552 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560552) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560552_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560552_9_valid : leaf_relativeHlawka320Band1BoxCap560552_9.Valid model_relativeHlawka320Band1BoxCap560552 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560552) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560552_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560552_10_valid : leaf_relativeHlawka320Band1BoxCap560552_10.Valid model_relativeHlawka320Band1BoxCap560552 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560552) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560552_10 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560552 : tree_relativeHlawka320Band1BoxCap560552.Valid model_relativeHlawka320Band1BoxCap560552 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560552_0_valid,leaf_relativeHlawka320Band1BoxCap560552_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560552_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560552_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560552_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560552_5_valid⟩,leaf_relativeHlawka320Band1BoxCap560552_6_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560552_7_valid,leaf_relativeHlawka320Band1BoxCap560552_8_valid⟩,leaf_relativeHlawka320Band1BoxCap560552_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560552_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560552 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(2101/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560552.orders model_relativeHlawka320Band1BoxCap560552.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560552,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560552.orders model_relativeHlawka320Band1BoxCap560552.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560552.orders model_relativeHlawka320Band1BoxCap560552.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560552.caps j).Valid (105/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560551_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560551_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_4_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560552.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560552.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560552,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560552.signs i (model_relativeHlawka320Band1BoxCap560552.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560552 p (105/32 : ℝ) (2101/640:ℚ) (2101/1461:ℚ) supportGridRelative2101d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2101d640n128,support_relativeHlawka320Band1BoxCap560552,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560552 valid_relativeHlawka320Band1BoxCap560552
private def cap_relativeHlawka320Band1BoxCap560553_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2000000000563/2000000000000:ℚ),(26523/10000000:ℚ),(54581/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560553_3_valid : cap_relativeHlawka320Band1BoxCap560553_3.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560553_3) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(559694851/5000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(559694851/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560553_4 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9997366898293/10000000000000:ℚ),(54577/100000000:ℚ),(237939/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560553_4_valid : cap_relativeHlawka320Band1BoxCap560553_4.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560553_4) (p:=(105/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(559694851/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(559694851/5000000000000:ℚ),(559694851/5000000000000:ℚ)⟩,⟨(559694851/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560553_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1998946846151/2000000000000:ℚ),(475841/100000000:ℚ),(475841/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560553_5_valid : cap_relativeHlawka320Band1BoxCap560553_5.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560553_5) (p:=(105/32:ℚ)) (caps:=![⟨(559694851/5000000000000:ℚ),(559694851/5000000000000:ℚ)⟩,⟨(559694851/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(559694851/5000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(5441341517/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560553_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997366898293/10000000000000:ℚ),(237939/50000000:ℚ),(54577/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560553_6_valid : cap_relativeHlawka320Band1BoxCap560553_6.Valid (105/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560553_6) (p:=(105/32:ℚ)) (caps:=![⟨(559694851/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(559694851/5000000000000:ℚ),(559694851/5000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5441341517/5000000000000:ℚ),(559694851/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560553 : ChartReplay 128 133 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2101d640n128 (by decide) (2101/1461:ℚ) 86387436409575119959688040584391553117543320447070487427632983310348577550217213122576825483994018099570517805566699363590095856902383066891003809721274432090742123073463547035705080844584776459136536730754750197593096812498750709757669358804663816070565103334772452081916089646451003848436125831458957735578438975087801596668044934351567733076410358610455817460371055356689081769062261401085882336287259463443458303922834607044463669410702864193030926388590079876096602255798017350343645259237705561943034826681212782113919919045808715174686411271891948425655050034478204616984973331939104804545564057743216797214810406903253557942134758154193255154860033286522211675760065830248695984096888180689153208190910739953664460394241674230399062144931521136510303868300164402818494437449820264791367681831589721527842600026776468813119566640053090708728295628841586670007941641371735870202091320102784114791818026902346425898712864289475819325438299178658919954332810478989676206166862622889381183382126468828407516086612218541554307862153619128197692835516328667927326243364385241105911499854677678456049060001918108450230091054358963758265384223654648922962262630864525810410442485789487144930195200643157376564182134216537433524933709439868069381427934868048395092035300731970013145727699248290629794402726335346611499948103918235065814001548469744729657144344484327492185456312153716967582774803857024875412970302143721832226758842851175839204347884763633371661772388876607403213009217568266319096407677582963620254647175744362973111136992800764792514707577082690427835879821870739438005851376673479166939167616391202830599579311442635217040968483217607199955669026779193944686848216746905370307007603637087270903734660753293607717716320720070838596815342610772562833063019487083941304840968958189667259009078442821553774735427085571392057726200400620891797097330670524901192968267728971686837023068256959630218635174714330337978573740908795202355198243677708288241470060876149042048211830901918404929721530837954555069697473434882948064260675894183158385650051375870567648278249353714496463536029146777466180535671978357431688829245987970510934467085632348460397322450884639721021363317042348213864490228641045259979809033298920562739415480642763344658865888977483848934073532187369939717210061894435709355616168340093818476204608889616725011921658007690086748207121888169171938596298057453814210093502637216657853340116914445397745533217033212014135127758148344968773543425230695335587687161187176165120986183621510185291075607392888553343216795820898397404940598278434450417156788563678733001731945092795521023081211670922294076778880279432438102338051701668848172220857335636692185427084029058253412861079246451011992709159671576854194649630780413359803258959079256005980652834251720455046828910864028287046059335496590040720737893303068909936702966599519477772401798293175373388889379191855278763989904806782795431701404778599397799943328322998884371641157478845423812636483214729907925879836975021516055889220773319305440497940364557577295199531022329270158493400033516368688819585209102021516248265561761378612866626470372852553653098160880360478988131471619638886755648742652318397482257623174650246410373831200337600056287347986946539738932431586267554613621819760366628647981685228175118993588128539435125754095578668260812122068471583673925357626071857724842208659234468225611151255537261259489579026605860011735807073222506202180990 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560550_0,cap_relativeHlawka320Band1BoxCap560551_0,cap_relativeHlawka320Band1BoxCap560551_2,cap_relativeHlawka320Band1BoxCap560553_3,cap_relativeHlawka320Band1BoxCap560553_4,cap_relativeHlawka320Band1BoxCap560553_5,cap_relativeHlawka320Band1BoxCap560553_6,cap_relativeHlawka320Band1BoxCap560550_6,cap_relativeHlawka320Band1BoxCap560550_5,cap_relativeHlawka320Band1BoxCap560550_7,cap_relativeHlawka320Band1BoxCap560550_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560553_0 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3605227063259218449185934700575174771527985369090970604104022545180829029252101587725897450747411730370978454078049216388848251461936872906255641620002266640322947978543519857944755378221680086580626997538318155617782975704781715692543037371617536 (-37786678777048872576453/9100000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_1 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3605041530967009880765618534499144339435708066571086684511686577458785296321577289286349704174275286734860003250511978313386715457395455826672685210376077321365341989567892560866661885897573949166439731328059176603518360049480537030465717322944768 (-37784733137330917373547/9100000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_2 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3605495138276965265932014724565882809567371272094695596795835549906915442590275286576266282930611248720445189788561863490378620305079603911276954423119506703364954141713987320202922035182695644777883299946955406900217216872511739199960507336867971 (-37789487782042403699931/9100000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_3 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3605207892717724220835786022302206745176190772505637850792957238708479422810974119811130057204693093902700143103657196092827133865088740004633080790662539738402236814176456759209153098751451835164637425772393436292337587197086723873690752801734785 (-188932388530367918236083/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_4 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3605420852428674244951828321099278950486328165518289688479668030945194068877862026262244019282219872641219364933535291967763915721284010495817006094524748934252996655847765884562148974786323033748353983758849458590898374717731190855291065933533445 (-37788709997898186030069/9100000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_5 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3605427286020724681975169691621532653928207450990609214184112911423381052383090976676328889957154143855655231398740251225547569849051414764087578334099751090708505941270654201709596874560013086970945766926883505612615661857771721018618094869844229 (-37788776441883671677293/9100000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_6 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3605395847374550779135663907032871701108031773921821333228618943123162828725629192302569972055024994589939228538423176645299051873517499278597032903728271437998387665050727300845214809163762881479858907312847188290750845184188924818942653045444864 (-94471118389876588483947/22750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_7 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3605330860280761570072498037158113163812785183726728831388423657241629077653246125735971215402097129406318197693491894462768058437856783037342117259433056457001676177966896666845665450884362420939253237796954649877797620846139819408169889586778368 (-188938831773383763498801/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_8 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3605024105569918054194300930386866392197169237714179116326289222850531955308488656371738601686663425220060291487797447198993396969579945944764438113887371943819190171999674354359645801247304109481492180442227161654405335269478405808815782215323904 (-23615344345319135747271/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_9 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3604230950462513127703364174028086141645942759024007766063250745260934634646850640188829285953087703184488520849327502565567797969387489829911348250181315673356093819653464143417937007086077761588131070699025432719211583315169078994582917355835520 (-188881191729399990023031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_10 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3603614992629275464056838388745510507243730252640368707424747473274420479508322097246812871637456975926527820479860271257882589911376534090201798538977650071293608930863941205892397656733586951379485314167957513646966836066883146141084023646630016 (-23606113755477401691021/5687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_11 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3605334142194115285382878846160126374339287306469563942524251181693544954608265360900230225758527943301653286439390591391255717487538876785590460420008494924441234377951723458057007650298716809232793642664723375254222188380883713994404582400725120 (-188939002474540606673031/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_12 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3605023167880388189873769415921653326782091677929265521912339585573902659542253225157207923840862007086840797752009733103028097583969826743545388447811162956013720495706578907529507389329932324026069438662212547002171287664745955167745511717806210 (-94461352628883182172417/22750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_13 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3604522676093951915442129565671247253397582134633199867851595950228108870055508673903685372262791686193322328772166174576349023052106426462339094480625035202016292221817998161570998104962285001966537059689444726947227597934017825767747023705731202 (-188896476023907100001199/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_14 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3604859176400429347596913124213500129944235274216269131901221927508489909072576545507451653080181182828920303791685802564217086918943491222421847017375162094413269597733177252975707951312009708359063881856568774574227826829057307354630328772759818 (-188914109463525131826969/45500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_15 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3605297624396322850630578881787777648904382331369005285083423357658994011227003677457835377864222453797769840461597338650427073698841006283168931662947626559770577179176003959287721774764805249191726705124290369554490905766705859465883187998134536 (-37787418399066039183573/9100000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_16 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3593354012388191370974764532564283912699952436651068997503226699659964649233945059733065395447402693773965656506867265037247666945957568575155895139080943187445991416893150942065210786146748494264929493905693006915318488148321026189339208183746824 (-2942362189504676438139/710937500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560553_17 : ReplayLeaf 133 11 := (decodeReplayLeaf 16 3602287823334750164823661671214859638438171087386740826009595652087223129400803988622607300085483923302439714164091986057309034302018281485716969326568944832382686633475747626670486902443953715415407868814631152339015750273964527011449500867043458 (-94389679133865164097417/22750000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560553 : ChartTree 133 11 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560553_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560553_1)
                  (.split 0 true
                    (.leaf leaf_relativeHlawka320Band1BoxCap560553_2)
                    (.split 0 false
                      (.leaf leaf_relativeHlawka320Band1BoxCap560553_3)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band1BoxCap560553_4)
                        (.leaf leaf_relativeHlawka320Band1BoxCap560553_5))))))
              (.leaf leaf_relativeHlawka320Band1BoxCap560553_6))
            (.split 1 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560553_7)
              (.leaf leaf_relativeHlawka320Band1BoxCap560553_8)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560553_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560553_10))
            (.leaf leaf_relativeHlawka320Band1BoxCap560553_11)))
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap560553_12)
          (.leaf leaf_relativeHlawka320Band1BoxCap560553_13)))
      (.leaf leaf_relativeHlawka320Band1BoxCap560553_14))
    (.split 0 true
      (.split 2 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560553_15)
        (.leaf leaf_relativeHlawka320Band1BoxCap560553_16))
      (.leaf leaf_relativeHlawka320Band1BoxCap560553_17))

private def supportIndex_relativeHlawka320Band1BoxCap560553 {n : ℕ} (start : ℕ) (h : start+n≤133)
    (j : Fin n) : Fin 133 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560553_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560553.support (supportIndex_relativeHlawka320Band1BoxCap560553 0 (by decide) j)).witness).Valid supportGridRelative2101d640n128 (2101/1461:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560553_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560553.support (supportIndex_relativeHlawka320Band1BoxCap560553 64 (by decide) j)).witness).Valid supportGridRelative2101d640n128 (2101/1461:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560553_through133 : ∀ j : Fin 5, ((model_relativeHlawka320Band1BoxCap560553.support (supportIndex_relativeHlawka320Band1BoxCap560553 128 (by decide) j)).witness).Valid supportGridRelative2101d640n128 (2101/1461:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560553 : ∀ j, ((model_relativeHlawka320Band1BoxCap560553.support j).witness).Valid supportGridRelative2101d640n128 (2101/1461:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560553 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560553_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560553 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560553_through128 a
    rwa [hEq] at hValid
  by_cases ht133 : j.val<133
  · let a : Fin 5 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560553 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560553_through133 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560553_0_valid : leaf_relativeHlawka320Band1BoxCap560553_0.Valid model_relativeHlawka320Band1BoxCap560553 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560553_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_1_valid : leaf_relativeHlawka320Band1BoxCap560553_1.Valid model_relativeHlawka320Band1BoxCap560553 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560553_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_2_valid : leaf_relativeHlawka320Band1BoxCap560553_2.Valid model_relativeHlawka320Band1BoxCap560553 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560553_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_3_valid : leaf_relativeHlawka320Band1BoxCap560553_3.Valid model_relativeHlawka320Band1BoxCap560553 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560553_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_4_valid : leaf_relativeHlawka320Band1BoxCap560553_4.Valid model_relativeHlawka320Band1BoxCap560553 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560553_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_5_valid : leaf_relativeHlawka320Band1BoxCap560553_5.Valid model_relativeHlawka320Band1BoxCap560553 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560553_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_6_valid : leaf_relativeHlawka320Band1BoxCap560553_6.Valid model_relativeHlawka320Band1BoxCap560553 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560553_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_7_valid : leaf_relativeHlawka320Band1BoxCap560553_7.Valid model_relativeHlawka320Band1BoxCap560553 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560553_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_8_valid : leaf_relativeHlawka320Band1BoxCap560553_8.Valid model_relativeHlawka320Band1BoxCap560553 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560553_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_9_valid : leaf_relativeHlawka320Band1BoxCap560553_9.Valid model_relativeHlawka320Band1BoxCap560553 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560553_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_10_valid : leaf_relativeHlawka320Band1BoxCap560553_10.Valid model_relativeHlawka320Band1BoxCap560553 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560553_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_11_valid : leaf_relativeHlawka320Band1BoxCap560553_11.Valid model_relativeHlawka320Band1BoxCap560553 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560553_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_12_valid : leaf_relativeHlawka320Band1BoxCap560553_12.Valid model_relativeHlawka320Band1BoxCap560553 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560553_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_13_valid : leaf_relativeHlawka320Band1BoxCap560553_13.Valid model_relativeHlawka320Band1BoxCap560553 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560553_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_14_valid : leaf_relativeHlawka320Band1BoxCap560553_14.Valid model_relativeHlawka320Band1BoxCap560553 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560553_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_15_valid : leaf_relativeHlawka320Band1BoxCap560553_15.Valid model_relativeHlawka320Band1BoxCap560553 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560553_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_16_valid : leaf_relativeHlawka320Band1BoxCap560553_16.Valid model_relativeHlawka320Band1BoxCap560553 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560553_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560553_17_valid : leaf_relativeHlawka320Band1BoxCap560553_17.Valid model_relativeHlawka320Band1BoxCap560553 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560553) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560553_17 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560553 : tree_relativeHlawka320Band1BoxCap560553.Valid model_relativeHlawka320Band1BoxCap560553 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560553_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560553_1_valid,⟨leaf_relativeHlawka320Band1BoxCap560553_2_valid,⟨leaf_relativeHlawka320Band1BoxCap560553_3_valid,⟨leaf_relativeHlawka320Band1BoxCap560553_4_valid,leaf_relativeHlawka320Band1BoxCap560553_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560553_6_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560553_7_valid,leaf_relativeHlawka320Band1BoxCap560553_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560553_9_valid,leaf_relativeHlawka320Band1BoxCap560553_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560553_11_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560553_12_valid,leaf_relativeHlawka320Band1BoxCap560553_13_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560553_14_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560553_15_valid,leaf_relativeHlawka320Band1BoxCap560553_16_valid⟩,leaf_relativeHlawka320Band1BoxCap560553_17_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560553 (p : ℝ) (hpa : (105/32 : ℝ)≤p) (hpb : p≤(2101/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560553.orders model_relativeHlawka320Band1BoxCap560553.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560553,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560553.orders model_relativeHlawka320Band1BoxCap560553.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560553.orders model_relativeHlawka320Band1BoxCap560553.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560553.caps j).Valid (105/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560550_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560551_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560551_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560553_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560553_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560553_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560553_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560550_4_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560553.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560553.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560553,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560553.signs i (model_relativeHlawka320Band1BoxCap560553.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560553 p (105/32 : ℝ) (2101/640:ℚ) (2101/1461:ℚ) supportGridRelative2101d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2101d640n128,support_relativeHlawka320Band1BoxCap560553,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560553 valid_relativeHlawka320Band1BoxCap560553
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (105/32 : ℝ)≤p) (hb : p≤(2101/640 : ℝ)) (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 4 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (32545027/27300000 : ℝ) (10198753/4550000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560550 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560551 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560552 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560553 p ha hb X h he ht

#print axioms solution
