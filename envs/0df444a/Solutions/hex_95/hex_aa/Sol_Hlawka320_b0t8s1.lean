-- Prove2me | solution 1 for Hlawka320.b0t8s1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T10:24:47.079176+00:00
-- url     : https://prove2.me/submissions/bfbd3071-a3fc-4231-8a77-0d85a3a26e1c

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

def gridExponentsRelative257d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113635724457, 10113635724460), (10227670295896, 10227670295899), (10342102029993, 10342102029996),
  (10456929262366, 10456929262369), (10572150348183, 10572150348186), (10687763661790, 10687763661793), (10803767596348, 10803767596351),
  (10920160563473, 10920160563476), (11036940992892, 11036940992895), (11154107332103, 11154107332106), (11271658046052, 11271658046055),
  (11389591616807, 11389591616810), (11507906543246, 11507906543249), (11626601340758, 11626601340761), (11745674540941, 11745674540944),
  (11865124691313, 11865124691316), (11984950355036, 11984950355039), (12105150110631, 12105150110634), (12225722551717, 12225722551720),
  (12346666286746, 12346666286749), (12467979938748, 12467979938751), (12589662145081, 12589662145084), (12711711557186, 12711711557189),
  (12834126840351, 12834126840354), (12956906673479, 12956906673482), (13080049748858, 13080049748861), (13203554771941, 13203554771944),
  (13327420461130, 13327420461133), (13451645547562, 13451645547565), (13576228774905, 13576228774908), (13701168899153, 13701168899156),
  (13826464688428, 13826464688431), (13952114922790, 13952114922793), (14078118394044, 14078118394047), (14204473905556, 14204473905559),
  (14331180272075, 14331180272078), (14458236319551, 14458236319554), (14585640884965, 14585640884968), (14713392816159, 14713392816162),
  (14841490971669, 14841490971672), (14969934220563, 14969934220566), (15098721442285, 15098721442288), (15227851526492, 15227851526495),
  (15357323372911, 15357323372914), (15487135891181, 15487135891184), (15617288000712, 15617288000715), (15747778630541, 15747778630544),
  (15878606719191, 15878606719194), (16009771214532, 16009771214535), (16141271073649, 16141271073652), (16273105262707, 16273105262710),
  (16405272756826, 16405272756829), (16537772539950, 16537772539953), (16670603604723, 16670603604726), (16803764952368, 16803764952371),
  (16937255592570, 16937255592573), (17071074543352, 17071074543355), (17205220830968, 17205220830971), (17339693489784, 17339693489787),
  (17474491562169, 17474491562172), (17609614098388, 17609614098391), (17745060156495, 17745060156498), (17880828802226, 17880828802229),
  (18016919108899, 18016919108902), (18153330157313, 18153330157316), (18290061035648, 18290061035651), (18427110839367, 18427110839370),
  (18564478671125, 18564478671128), (18702163640670, 18702163640673), (18840164864756, 18840164864759), (18978481467048, 18978481467051),
  (19117112578037, 19117112578040), (19256057334953, 19256057334956), (19395314881677, 19395314881680), (19534884368658, 19534884368661),
  (19674764952832, 19674764952835), (19814955797537, 19814955797540), (19955456072440, 19955456072443), (20096264953452, 20096264953455),
  (20237381622652, 20237381622655), (20378805268218, 20378805268221), (20520535084343, 20520535084346), (20662570271169, 20662570271172),
  (20804910034711, 20804910034714), (20947553586788, 20947553586791), (21090500144957, 21090500144960), (21233748932435, 21233748932438),
  (21377299178043, 21377299178046), (21521150116132, 21521150116135), (21665300986521, 21665300986524), (21809751034435, 21809751034438),
  (21954499510436, 21954499510439), (22099545670368, 22099545670371), (22244888775291, 22244888775294), (22390528091424, 22390528091427),
  (22536462890085, 22536462890088), (22682692447632, 22682692447635), (22829216045408, 22829216045411), (22976032969683, 22976032969686),
  (23123142511599, 23123142511602), (23270543967116, 23270543967119), (23418236636958, 23418236636961), (23566219826559, 23566219826562),
  (23714492846013, 23714492846016), (23863055010024, 23863055010027), (24011905637850, 24011905637853), (24161044053259, 24161044053262),
  (24310469584477, 24310469584480), (24460181564141, 24460181564144), (24610179329252, 24610179329255), (24760462221125, 24760462221128),
  (24911029585349, 24911029585352), (25061880771736, 25061880771739), (25213015134277, 25213015134280), (25364432031103, 25364432031106),
  (25516130824434, 25516130824437), (25668110880542, 25668110880545), (25820371569707, 25820371569710), (25972912266175, 25972912266178),
  (26125732348118, 26125732348121), (26278831197591, 26278831197594), (26432208200497, 26432208200500), (26585862746543, 26585862746546),
  (26739794229205, 26739794229208), (26894002045687, 26894002045690), (27048485596884, 27048485596887), (27203244287348, 27203244287351),
  (27358277525247, 27358277525250)
]

def supportGridRelative257d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative257d80n128[i.val]!⟩

theorem supportGridValidRelative257d80n128 : supportGridRelative257d80n128.Valid (257/177:ℚ) (257/177:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (513/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2413335622337/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (66935200979/400000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12413335622337/10000000000000 : ℝ) ^ (513/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12413335622337/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(513/160:ℚ)) ⟨12413335622337, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3521678911703/2500000000000 : ℝ) ^ (513/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3521678911703/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(513/160:ℚ)) ⟨3521678911703, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (513/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(3320857/2850000:ℚ),(24633869/10687500:ℚ),(709413/1000000:ℚ),(2413335622337/10000000000000:ℚ),(66935200979/400000000000:ℚ)⟩
private def cap_relativeHlawka320b0t8Branch10_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1630239/25000000:ℚ),(1630239/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0t8Branch10_0_valid : cap_relativeHlawka320b0t8Branch10_0.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0t8Branch10_0) (p:=(513/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(1083484184623/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1083484184623/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0t8Branch10_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8238759935773/10000000000000:ℚ),(41745757/100000000:ℚ),(1219171/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0t8Branch10_1_valid : cap_relativeHlawka320b0t8Branch10_1.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0t8Branch10_1) (p:=(513/160:ℚ)) (caps:=![⟨(1083484184623/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1083484184623/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0t8Branch10_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8238759935773/10000000000000:ℚ),(1219171/20000000:ℚ),(41745757/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0t8Branch10_2_valid : cap_relativeHlawka320b0t8Branch10_2.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0t8Branch10_2) (p:=(513/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1083484184623/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(1083484184623/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0t8Branch10_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000022337/10000000000000:ℚ),(1630239/25000000:ℚ),(6033339/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0t8Branch10_3_valid : cap_relativeHlawka320b0t8Branch10_3.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0t8Branch10_3) (p:=(513/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1083484184623/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1083484184623/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0t8Branch10_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1663489188857/2500000000000:ℚ),(19884419/50000000:ℚ),(19884419/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0t8Branch10_4_valid : cap_relativeHlawka320b0t8Branch10_4.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0t8Branch10_4) (p:=(513/160:ℚ)) (caps:=![⟨(1083484184623/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(1083484184623/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0t8Branch10_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1795020113857/2500000000000:ℚ),(19884419/50000000:ℚ),(7311591/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0t8Branch10_5_valid : cap_relativeHlawka320b0t8Branch10_5.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0t8Branch10_5) (p:=(513/160:ℚ)) (caps:=![⟨(1083484184623/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(1083484184623/10000000000000:ℚ),(99392859301/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99392859301/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0t8Branch10_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1163326162081/2000000000000:ℚ),(35470407/100000000:ℚ),(50291313/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0t8Branch10_6_valid : cap_relativeHlawka320b0t8Branch10_6.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0t8Branch10_6) (p:=(513/160:ℚ)) (caps:=![⟨(1083484184623/10000000000000:ℚ),(99392859301/250000000000:ℚ)⟩,⟨(1083484184623/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99392859301/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0t8Branch10 : ChartReplay 128 125 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative257d80n128 (by decide) (257/177:ℚ) 44033741947392428808613849094670638866210980972438001223164392632836931085131173273428548440811593818289209611970896521739607945095416667820383972107525706574458540052490865153676464124420317575026019264373637633713743803315514326034426332470711666810144923892303871990297881114025990233367271533002216212395928989887217997163646007217023304198526031120319185653996037010907100685994871535436748484805580811013658784241849225460387218881163741090922183219873520795722128176302774292051966285588482482783433016440052561406389551003657773018461274925805280992860232398098451059245092832086206650238701512594404129418728378839723611206107633747936985372061967387191880336283533164251571448153308903905496530941078538084098773996122316903458475283519908606396019887003459434899669800211153333589908313549099952445107685603869941665575738810167771815221618053857238036723503451921587899313909644807763354387998152309370367896503318449604624270627940787922968484209546598997325955696718570527246247325834488701540530330160884652898447440027416065113290081186894055759145252069436577090295917474777694306305980649978913549077748157303641405888336913995379812867846720123886457757355959293419639787043099209264961318397172256979344102620488512949810900619720736011960465430551669181596177306057157573267569397547275807323439644983778771415010476700198177860138440359028437741786229612898657380551311112707642702906445082197106708003121926626701601070363054482260363319747392322597806934795239704288470085166672545870757811024389233865239507939747964431385483046503516909016247433369216872186858821537885856227673547903529900231702917212357237343458390600894139831396638882983580246871663352599981481587496308450109653778421870566993353206757168553269338254883977204693810964497138886729005425939016208399847792875396570788411807702800834194751753037375941367495126835304788751282948104908618859703358641537318594867510060106524626663645614329552374582853153029624641736439429011173728966847182857793790269387885470846871948171452115154600757738874408224107947367187463085092470324761961701765058185175721413156980158723663373856956830194539585916158757622746751918789460520890740064545924325592399722482830759455833108772863748515260631715397526173776977853660451957450471725488835163492928550544594896460004190711243033222439113904585553247553850047875660784786150684695215346297151560951216408571544380118659476708466288663514229773230230405174057604108011376965134119625717715399924903476415372617441708914790511176208400743164260548235658039311437221491071530311853491334316980958047168276084379886240312775894575989906098377769367649381980889984977148026453254503786710590082240217289648863429434666219451140256244968794435812198491882088878564434754567821614503858063229697004734469807931537909239725257394868763329680371508039643175918734040432426690002617447838790187664407588221297900062458767018546663956264606295536693434589286007120432912927981656351665343729893507324269980463610142216439236742665508611431713776657999303783244018899215796993683690010874554387326290864267198604137156919393056453804496621814084348285218620872481435960202988645248119749530502239082317395809807380894531393522932591382308169492903169680353300083068 j.val
  caps := ![cap_relativeHlawka320b0t8Branch10_0,cap_relativeHlawka320b0t8Branch10_1,cap_relativeHlawka320b0t8Branch10_2,cap_relativeHlawka320b0t8Branch10_3,cap_relativeHlawka320b0t8Branch10_4,cap_relativeHlawka320b0t8Branch10_5,cap_relativeHlawka320b0t8Branch10_6]
  extra := asRow ((fun j => (1/4:ℚ)*pairCoordForm 0 0 j)-pairCoordForm 0 1)

private def leaf_relativeHlawka320b0t8Branch10_0 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 3465095510132757323871604573323973185752970792459907133756654347870297689381067681901943170991843435098072695109961201439459092761111623563946199236665122622167898599081828396044745624979553925325183455160630622445386849452937228766718243034702080 (-758286818652597502017/190000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_1 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 3369034323021356439646301340981145821320362345643081313216870009288090108486903835282050190233083310772899643860483149396244484392221896626416781260937568980444721715976448819591888698313732256890818895971433601421265318977128395615847194352230656 (-18431630329984810343007/4750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_2 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 3424696719564801770747664056655307561306271911600060110079667600691512696227427752192716142520260691967604484681107544204794083708185625580709372906274128895964642474223117252689717176179975172908671063752594692383501809335653923251635876708544641 (-1873615337139028281177/475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_3 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 3358380138304183386245900270768009420646009787921423264029542201785094738000132388549465924476488827960633754129527875336683540135350080787207588506687113788616301299264817067207428362109990520019275955000228633898157096789594519702627043335545088 (-8908496035037676097957/2250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_4 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 3097922024700306704927295957219406765920203870657713502124866866216063175929899547451407435634735930546743209008837101505549813172836233735100669884934200999634683699020319286109141114583304754718644485146337925886889601703917022337204042513850624 (-14016791916772229293997/3562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_5 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 3049407948004360136194852567766652972552035200918880537992172546898012918215206951517787426173026678751681331846624425957063264839539152541543472136469860867678627133413018523518482339707435385670311957791705776168556474874572541669938954494910593 (-168030284612439102615901/42750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_6 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 1314202872334577430214869144883370087004052397998155578082667708812752024243371695479345721165959505978810184972958201037127427898600573817313812833036559560033732417100257630325124937255783021768315847337939307880044893167270423873822351030005890 (-160575892918283811232663/42750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_7 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 3458758968948599359433143402432751359813979042760275192238168344750410402469255717321465154334340100348702267737825077265181074979818273271871278004842267829715932189268442710656739202516551610917378377567737850715794124830276994144614925955571968 (-9461252357154360391209/2375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_8 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 3256265696434296992976377804442127204740057496451274354168998552775541406269716734462803319719410865372261621032590864157545700255981846072900518831443918849154922419290322746488405688484797102679569421302238289161076242280386983409294847503622273 (-673022166561519299/171000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_9 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 2747240778996466573725451031224077324431585933457142520631625044888288654179863003084210051020336968294563340102555853660317242599937647791813135080442447354253071022940430494507918985024787011691605080373632064584737754436456917727098416049496320 (-84963501126779778534863/21375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_10 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 2244969362020300716579915779644175712562748702491245279517044146039776644233616921731297127604885298060072466209247809819890713474136523067326613286752009966012232568692579732738016822096462938333305625779324901813007010610456507431210515371417730 (-3660929355841540069483/950000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_11 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 2725209503028643561657028210802638692208922776859625465603184041388707382893711923829136974486576759817341158089319840002968065329349604421564277453811387048372322453027898082531509647487602753094319978910983039378130675918260063924708946780430592 (-85143309172970736847363/21375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_12 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 2254747380059765787764480911586733569776878131954425233106424397666677223169770849007075366582762779874679344105323904254196717187281317918494941174429593500171267797927162160858016046061486354774846081560907302421163503265700926942148964097192066 (-82387470552209220929699/21375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_13 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 2409078469921044987587890329397185746835999217511365741400976479876044553174207643468255794858594827728576547122126375463710362967104100544987527214251406065864664597693449189895425086122164675489641747433947456267551941367763952687824176661471488 (-42452897792262078719491/10687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_14 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 2053278168699537787536296173019574077386542708922167064195860826694176093112596892939474408111075656457734434111796424741671414964335567433252476836503424931501394978063590118845756217035640674354598138958464259042014037513596905722332550257455234 (-33634400857509732493103/8550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch10_15 : ReplayLeaf 125 7 := (decodeReplayLeaf 16 1325261982646959500058046516543430544888949256551917553190958330107759639412626533904901207623185892447833144876913173911885343921435128961935577506131796544371065823530984708194667027105729970310998972485543756464474688180507351902249968534569090 (-17842777313551809185589/4750000000000000000000:ℚ) true)

private def tree_relativeHlawka320b0t8Branch10 : ChartTree 125 7 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320b0t8Branch10_0)
          (.leaf leaf_relativeHlawka320b0t8Branch10_1))
        (.leaf leaf_relativeHlawka320b0t8Branch10_2))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320b0t8Branch10_3)
          (.leaf leaf_relativeHlawka320b0t8Branch10_4))
        (.split 2 true
          (.leaf leaf_relativeHlawka320b0t8Branch10_5)
          (.leaf leaf_relativeHlawka320b0t8Branch10_6))))
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.leaf leaf_relativeHlawka320b0t8Branch10_7)
          (.leaf leaf_relativeHlawka320b0t8Branch10_8))
        (.split 0 true
          (.leaf leaf_relativeHlawka320b0t8Branch10_9)
          (.leaf leaf_relativeHlawka320b0t8Branch10_10)))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_relativeHlawka320b0t8Branch10_11)
          (.leaf leaf_relativeHlawka320b0t8Branch10_12))
        (.split 0 true
          (.split 1 true
            (.leaf leaf_relativeHlawka320b0t8Branch10_13)
            (.leaf leaf_relativeHlawka320b0t8Branch10_14))
          (.leaf leaf_relativeHlawka320b0t8Branch10_15))))

private def supportIndex_relativeHlawka320b0t8Branch10 {n : ℕ} (start : ℕ) (h : start+n≤125)
    (j : Fin n) : Fin 125 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320b0t8Branch10_through48 : ∀ j : Fin 48, ((model_relativeHlawka320b0t8Branch10.support (supportIndex_relativeHlawka320b0t8Branch10 0 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320b0t8Branch10_through96 : ∀ j : Fin 48, ((model_relativeHlawka320b0t8Branch10.support (supportIndex_relativeHlawka320b0t8Branch10 48 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320b0t8Branch10_through125 : ∀ j : Fin 29, ((model_relativeHlawka320b0t8Branch10.support (supportIndex_relativeHlawka320b0t8Branch10 96 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320b0t8Branch10 : ∀ j, ((model_relativeHlawka320b0t8Branch10.support j).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht48 : j.val<48
  · let a : Fin 48 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320b0t8Branch10 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320b0t8Branch10_through48 a
    rwa [hEq] at hValid
  by_cases ht96 : j.val<96
  · let a : Fin 48 := ⟨j.val-48,by omega⟩
    have hEq : supportIndex_relativeHlawka320b0t8Branch10 48 (by decide) a=j := by
      apply Fin.ext
      change 48+(j.val-48)=j.val
      omega
    have hValid := support_relativeHlawka320b0t8Branch10_through96 a
    rwa [hEq] at hValid
  by_cases ht125 : j.val<125
  · let a : Fin 29 := ⟨j.val-96,by omega⟩
    have hEq : supportIndex_relativeHlawka320b0t8Branch10 96 (by decide) a=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have hValid := support_relativeHlawka320b0t8Branch10_through125 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320b0t8Branch10_0_valid : leaf_relativeHlawka320b0t8Branch10_0.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320b0t8Branch10_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_1_valid : leaf_relativeHlawka320b0t8Branch10_1.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320b0t8Branch10_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_2_valid : leaf_relativeHlawka320b0t8Branch10_2.Valid model_relativeHlawka320b0t8Branch10 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320b0t8Branch10_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_3_valid : leaf_relativeHlawka320b0t8Branch10_3.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320b0t8Branch10_3 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_4_valid : leaf_relativeHlawka320b0t8Branch10_4.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320b0t8Branch10_4 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_5_valid : leaf_relativeHlawka320b0t8Branch10_5.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320b0t8Branch10_5 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_6_valid : leaf_relativeHlawka320b0t8Branch10_6.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320b0t8Branch10_6 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_7_valid : leaf_relativeHlawka320b0t8Branch10_7.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka320b0t8Branch10_7 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_8_valid : leaf_relativeHlawka320b0t8Branch10_8.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320b0t8Branch10_8 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_9_valid : leaf_relativeHlawka320b0t8Branch10_9.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320b0t8Branch10_9 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_10_valid : leaf_relativeHlawka320b0t8Branch10_10.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320b0t8Branch10_10 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_11_valid : leaf_relativeHlawka320b0t8Branch10_11.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka320b0t8Branch10_11 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_12_valid : leaf_relativeHlawka320b0t8Branch10_12.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320b0t8Branch10_12 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_13_valid : leaf_relativeHlawka320b0t8Branch10_13.Valid model_relativeHlawka320b0t8Branch10 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320b0t8Branch10_13 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_14_valid : leaf_relativeHlawka320b0t8Branch10_14.Valid model_relativeHlawka320b0t8Branch10 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320b0t8Branch10_14 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch10_15_valid : leaf_relativeHlawka320b0t8Branch10_15.Valid model_relativeHlawka320b0t8Branch10 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch10) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320b0t8Branch10_15 (by decide +kernel)

private theorem valid_relativeHlawka320b0t8Branch10 : tree_relativeHlawka320b0t8Branch10.Valid model_relativeHlawka320b0t8Branch10 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320b0t8Branch10_0_valid,leaf_relativeHlawka320b0t8Branch10_1_valid⟩,leaf_relativeHlawka320b0t8Branch10_2_valid⟩,⟨⟨leaf_relativeHlawka320b0t8Branch10_3_valid,leaf_relativeHlawka320b0t8Branch10_4_valid⟩,⟨leaf_relativeHlawka320b0t8Branch10_5_valid,leaf_relativeHlawka320b0t8Branch10_6_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320b0t8Branch10_7_valid,leaf_relativeHlawka320b0t8Branch10_8_valid⟩,⟨leaf_relativeHlawka320b0t8Branch10_9_valid,leaf_relativeHlawka320b0t8Branch10_10_valid⟩⟩,⟨⟨leaf_relativeHlawka320b0t8Branch10_11_valid,leaf_relativeHlawka320b0t8Branch10_12_valid⟩,⟨⟨leaf_relativeHlawka320b0t8Branch10_13_valid,leaf_relativeHlawka320b0t8Branch10_14_valid⟩,leaf_relativeHlawka320b0t8Branch10_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0t8Branch10 (p : ℝ) (hpa : (513/160 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3320857/2850000 : ℝ) (24633869/10687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (1/4 : ℝ)*pair X 0 0 - pair X 0 1 ≤ 0) (hRegion : (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).Contains X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0t8Branch10.orders model_relativeHlawka320b0t8Branch10.signs := by
    simpa only [model_relativeHlawka320b0t8Branch10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0t8Branch10.orders model_relativeHlawka320b0t8Branch10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0t8Branch10.orders model_relativeHlawka320b0t8Branch10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0t8Branch10.caps j).Valid (513/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0t8Branch10_0_valid
    · exact cap_relativeHlawka320b0t8Branch10_1_valid
    · exact cap_relativeHlawka320b0t8Branch10_2_valid
    · exact cap_relativeHlawka320b0t8Branch10_3_valid
    · exact cap_relativeHlawka320b0t8Branch10_4_valid
    · exact cap_relativeHlawka320b0t8Branch10_5_valid
    · exact cap_relativeHlawka320b0t8Branch10_6_valid
  have hExtra : model_relativeHlawka320b0t8Branch10.extra.eval (chartPoint p X)≤model_relativeHlawka320b0t8Branch10.extra.bound := by
    simp only [model_relativeHlawka320b0t8Branch10,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0t8Branch10.signs i (model_relativeHlawka320b0t8Branch10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0t8Branch10 p (513/160 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridRelative257d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative257d80n128,support_relativeHlawka320b0t8Branch10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0t8Branch10] using hRegion) tree_relativeHlawka320b0t8Branch10 valid_relativeHlawka320b0t8Branch10
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0t8Branch30_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000022337/10000000000000:ℚ),(6033339/25000000:ℚ),(1630239/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0t8Branch30_2_valid : cap_relativeHlawka320b0t8Branch30_2.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0t8Branch30_2) (p:=(513/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0t8Branch30_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8238759935773/10000000000000:ℚ),(22932347/100000000:ℚ),(41745757/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0t8Branch30_5_valid : cap_relativeHlawka320b0t8Branch30_5.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0t8Branch30_5) (p:=(513/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0t8Branch30_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1795020113857/2500000000000:ℚ),(7311591/25000000:ℚ),(19884419/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0t8Branch30_6_valid : cap_relativeHlawka320b0t8Branch30_6.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0t8Branch30_6) (p:=(513/160:ℚ)) (caps:=![⟨(1083484184623/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(1083484184623/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(99392859301/250000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(99392859301/250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0t8Branch30_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6310286769177/10000000000000:ℚ),(50291313/100000000:ℚ),(3199661/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0t8Branch30_7_valid : cap_relativeHlawka320b0t8Branch30_7.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0t8Branch30_7) (p:=(513/160:ℚ)) (caps:=![⟨(99392859301/250000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(99392859301/250000000000:ℚ),(99392859301/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1083484184623/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99392859301/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0t8Branch30_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5200403094177/10000000000000:ℚ),(1813741/4000000:ℚ),(1813741/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0t8Branch30_8_valid : cap_relativeHlawka320b0t8Branch30_8.Valid (513/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0t8Branch30_8) (p:=(513/160:ℚ)) (caps:=![⟨(99392859301/250000000000:ℚ),(99392859301/250000000000:ℚ)⟩,⟨(99392859301/250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99392859301/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0t8Branch30 : ChartReplay 128 105 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative257d80n128 (by decide) (257/177:ℚ) 1137816877063815144891320852960506438870909994700146756504282356457690794982771825964429683357507181061608381526018483259026436043067094118127553247340307342920795944267768963329397774756863790665511600367662758617604316761229173009436146905027726345431275105896931584833710068627345621506032984356457926271838654685097278470373757308090810892255082914700579562733806615358516977200148226430448484610867635567366251238435132889255812324309099202183884356072561357544486037737800778760738623553184405203901923776226532319496502136381802870854090374217236387861484024188628077644817941437733004530101465008454181080427966507709791957010764674172156262326185671629935795430240785364789884372274165414627346203935172015401644698819523298139122725980289845536048123310247395410811835720669775914984582586283735099336285514046447759101219787783572066866437265017040234361842091274884833964663275774446865385332064661093800239397053323240836795346734024576743987248209398118598811480214844521444409324961344703362011366440562009974549264619270116686986083370049647646733860110889935634268078863734283901653927761775365627776777621498555329183288158752556596892479464666823797562432356456821473695625740136464161251232001829311946390891275021250558125261500851230656393463129655781643983509288085150855764014092990629985755922086725517459854560409281239799886023168891186262613107263223712633396786926737610009769306389748152125269419586089315148698403425364741563148970562372331363494632571319267274812769178486977416018872099261745839931329763656607913971168838841619501764238468389663538664966630299003347966022240709600828979614906273038508827159588594642041078043163624747880125845625463946849496387903930546900926880918294546077688993964388657475518868528988017016655405699935860487448667355985867736132525499284799814553320208430515584611262870605427135727553244632577915871358024648700846074254541095465839009245809923711376588966879133593887283185827927884353043070907345098901766771404005594569318617446399743686302594829417541614732668343116548824922918367617337847832299654784724813744954756436735672369214484902695163898014512561799162256748545761415049180782883873667026329463934377445142763418862598836994187242286296323353241448221374466347085485112665225148726413890786403572683722546860060154142530162101884936001478317390572822816201319252565252004369344331951807109725519641739025140640702540082656931899534044230032373842138623963376079211145361610415978569596536393093259477218826531330300854755475017442772539698312479608074600545067141770273772138388593601457166349983018456358440253750340704163134000904716768841655727962563192979887808504763337608665619663564524902186707659003834580085722072287331439 j.val
  caps := ![cap_relativeHlawka320b0t8Branch10_1,cap_relativeHlawka320b0t8Branch10_2,cap_relativeHlawka320b0t8Branch30_2,cap_relativeHlawka320b0t8Branch10_4,cap_relativeHlawka320b0t8Branch10_0,cap_relativeHlawka320b0t8Branch30_5,cap_relativeHlawka320b0t8Branch30_6,cap_relativeHlawka320b0t8Branch30_7,cap_relativeHlawka320b0t8Branch30_8,cap_relativeHlawka320b0t8Branch10_5,cap_relativeHlawka320b0t8Branch10_6]
  extra := asRow ((fun j => (1/4:ℚ)*pairCoordForm 0 0 j)-pairCoordForm 0 1)

private def leaf_relativeHlawka320b0t8Branch30_0 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3430392506237049895736101358892316886989947013485964043121640018455823693417209647549157732647286632743685231536594016817029624342695999183075856785028085670193485158942717094728066913886630836370254862112681335918594912757468775800274419990208768 (-1876731462007148788677/475000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_1 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 2905320491127867470784977318117766946829258171786119852367903338545785667993168522522631536909662438507433084315905183544279673569196856589762063906967905726520353913636797701746521773719280368994502256017738369178227744177982265900684083859046659 (-168757379265320772476003/42750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_2 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 2041216511998399173087016567844817001056293258261743611717626369378429031974074256680379923826412245420111853241154874134587370584514991794302417665770925973519868592881509882581868066674507823770578694971272229873882957132532179423954012634161411 (-1671853316607651527/427500000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_3 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 2671523651825919437164276129798389126095038659200997106852963461032980519361925421717291524886939152921034783679558270222547689893705240514535420281081301360337898852517181554245873897168519369128956279472425486269207536878668481508226439455252736 (-170296587500243661714097/42750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_4 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 1691547788658032986392711423307849921676318032302095424194885881430986009343722722642621447609622408386856404150114906371498342396532443184278944159082885184439517222925912666592321462449319413571598927713290221145977182086144459769671795279732995 (-18652508847100396464411/4750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_5 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 3206796608999358952817721379923110896386548990197500284495962243452228885739270553933700347267347081344376984606261192138211062857516286583166947247144592913386892828022140569195840850014528580255858689057238470726861689394378484859135710601748736 (-84531454717380727929119/21375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_6 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 2546633877346452909061813701702097428915217808891690465577017388623911745560925276100996668024695557005763788599770449814540570813177234760243887668779292268919549467684754974802987224494419811998030054210108543654663166332649840972679102481113344 (-170263774897290489754699/42750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_7 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 1847375977994150412177884566123491563803560622305678688509631592889684803640871452941865502654181417184415013953486794117523411963151404607709197489580006773972606271482388190421793276675098304571853270419338077202380617946633827584566868026228992 (-84736365891929414425981/21375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_8 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 1923915432835245869948732163791716432238315816362367042259370835888502509730705057585986515791581675704821282114548661796440412491875599404678499730308144752835407965874311252402035540632058194467915217792796660557892509637213060195791890299199618 (-4409502449515278602299/1125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_9 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 1739979687285481187288753805754533121367380438363280087113123925529254237021926569522098284238281243714437719348773565917828422785890942409917794818612734005641350280972513852681362387018010986957259687679280734553683043609678013056931467377053826 (-339907286545777432408991/85500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_10 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 1782183660432619193336606142952888095082874152575089890638700293574508994960122735082343607617410986117972699040714768742650806965372578124556560377005067933545243358734466380191403987331837196887832419845679812599698825177023252218838500216660096 (-167790673887096536151229/42750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_11 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 2674652226894577608807794112559291523461698290699121861097668831146263456629630237831430104497965899612680987901656393534913641036975429834922857552145513015007954999473563486306391429404812999524286978314401935213625997736513032699295908255572233 (-18896450068045604251999/4750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_12 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 2454611709743112300405985277244846820795533144061163857434740593957995430890232486653575399563800941931516800123822930880687398935886987029950766958468287662105478771801635799611970739365063834342305252469232671037700648630353880613675000145453321 (-168319421376670533518419/42750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_13 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 2179201797979277192227513542845817124625468409656936137832138744708350658426040818036955527119615308323421850422463175797504962284985689213857895748156039517860959538375100127178988532426372518858167052346982921252109952649238889778543880035442954 (-84672244092292325038789/21375000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_14 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 1668418530344883222300511754192095333210798288799420674737886958748228753598950327430833214919013652898425706654034496704040180905213695610319949282778693089699461258159305635727221653644583711277492695111656185355478377591722876230658326493733123 (-42070012527432209856991/10687500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0t8Branch30_15 : ReplayLeaf 105 11 := (decodeReplayLeaf 16 1677467546868929063634246870851918068606717135654931788635742090751276623939266831660789834657496219514844493941008081084454449056863393183620822401225236015622677709300239307379617143710620159470755437644289210443784408263038929812987876493283458 (-4668276184109137422999/1187500000000000000000:ℚ) true)

private def tree_relativeHlawka320b0t8Branch30 : ChartTree 105 11 :=
  .split 1 false
    (.split 2 true
      (.split 0 true
        (.leaf leaf_relativeHlawka320b0t8Branch30_0)
        (.split 2 false
          (.leaf leaf_relativeHlawka320b0t8Branch30_1)
          (.leaf leaf_relativeHlawka320b0t8Branch30_2)))
      (.split 0 true
        (.leaf leaf_relativeHlawka320b0t8Branch30_3)
        (.leaf leaf_relativeHlawka320b0t8Branch30_4)))
    (.split 0 true
      (.split 2 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka320b0t8Branch30_5)
            (.split 1 true
              (.leaf leaf_relativeHlawka320b0t8Branch30_6)
              (.leaf leaf_relativeHlawka320b0t8Branch30_7)))
          (.leaf leaf_relativeHlawka320b0t8Branch30_8))
        (.split 2 true
          (.leaf leaf_relativeHlawka320b0t8Branch30_9)
          (.leaf leaf_relativeHlawka320b0t8Branch30_10)))
      (.split 2 true
        (.split 2 false
          (.split 0 true
            (.split 1 true
              (.leaf leaf_relativeHlawka320b0t8Branch30_11)
              (.leaf leaf_relativeHlawka320b0t8Branch30_12))
            (.leaf leaf_relativeHlawka320b0t8Branch30_13))
          (.leaf leaf_relativeHlawka320b0t8Branch30_14))
        (.leaf leaf_relativeHlawka320b0t8Branch30_15)))

private def supportIndex_relativeHlawka320b0t8Branch30 {n : ℕ} (start : ℕ) (h : start+n≤105)
    (j : Fin n) : Fin 105 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320b0t8Branch30_through48 : ∀ j : Fin 48, ((model_relativeHlawka320b0t8Branch30.support (supportIndex_relativeHlawka320b0t8Branch30 0 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320b0t8Branch30_through96 : ∀ j : Fin 48, ((model_relativeHlawka320b0t8Branch30.support (supportIndex_relativeHlawka320b0t8Branch30 48 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320b0t8Branch30_through105 : ∀ j : Fin 9, ((model_relativeHlawka320b0t8Branch30.support (supportIndex_relativeHlawka320b0t8Branch30 96 (by decide) j)).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320b0t8Branch30 : ∀ j, ((model_relativeHlawka320b0t8Branch30.support j).witness).Valid supportGridRelative257d80n128 (257/177:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht48 : j.val<48
  · let a : Fin 48 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320b0t8Branch30 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320b0t8Branch30_through48 a
    rwa [hEq] at hValid
  by_cases ht96 : j.val<96
  · let a : Fin 48 := ⟨j.val-48,by omega⟩
    have hEq : supportIndex_relativeHlawka320b0t8Branch30 48 (by decide) a=j := by
      apply Fin.ext
      change 48+(j.val-48)=j.val
      omega
    have hValid := support_relativeHlawka320b0t8Branch30_through96 a
    rwa [hEq] at hValid
  by_cases ht105 : j.val<105
  · let a : Fin 9 := ⟨j.val-96,by omega⟩
    have hEq : supportIndex_relativeHlawka320b0t8Branch30 96 (by decide) a=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have hValid := support_relativeHlawka320b0t8Branch30_through105 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320b0t8Branch30_0_valid : leaf_relativeHlawka320b0t8Branch30_0.Valid model_relativeHlawka320b0t8Branch30 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320b0t8Branch30_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_1_valid : leaf_relativeHlawka320b0t8Branch30_1.Valid model_relativeHlawka320b0t8Branch30 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320b0t8Branch30_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_2_valid : leaf_relativeHlawka320b0t8Branch30_2.Valid model_relativeHlawka320b0t8Branch30 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320b0t8Branch30_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_3_valid : leaf_relativeHlawka320b0t8Branch30_3.Valid model_relativeHlawka320b0t8Branch30 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 2 true true).bisect 0 true false) leaf_relativeHlawka320b0t8Branch30_3 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_4_valid : leaf_relativeHlawka320b0t8Branch30_4.Valid model_relativeHlawka320b0t8Branch30 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka320b0t8Branch30_4 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_5_valid : leaf_relativeHlawka320b0t8Branch30_5.Valid model_relativeHlawka320b0t8Branch30 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320b0t8Branch30_5 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_6_valid : leaf_relativeHlawka320b0t8Branch30_6.Valid model_relativeHlawka320b0t8Branch30 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_relativeHlawka320b0t8Branch30_6 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_7_valid : leaf_relativeHlawka320b0t8Branch30_7.Valid model_relativeHlawka320b0t8Branch30 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_relativeHlawka320b0t8Branch30_7 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_8_valid : leaf_relativeHlawka320b0t8Branch30_8.Valid model_relativeHlawka320b0t8Branch30 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false).bisect 2 true true) leaf_relativeHlawka320b0t8Branch30_8 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_9_valid : leaf_relativeHlawka320b0t8Branch30_9.Valid model_relativeHlawka320b0t8Branch30 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 2 true false) leaf_relativeHlawka320b0t8Branch30_9 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_10_valid : leaf_relativeHlawka320b0t8Branch30_10.Valid model_relativeHlawka320b0t8Branch30 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 2 true true) leaf_relativeHlawka320b0t8Branch30_10 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_11_valid : leaf_relativeHlawka320b0t8Branch30_11.Valid model_relativeHlawka320b0t8Branch30 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320b0t8Branch30_11 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_12_valid : leaf_relativeHlawka320b0t8Branch30_12.Valid model_relativeHlawka320b0t8Branch30 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320b0t8Branch30_12 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_13_valid : leaf_relativeHlawka320b0t8Branch30_13.Valid model_relativeHlawka320b0t8Branch30 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320b0t8Branch30_13 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_14_valid : leaf_relativeHlawka320b0t8Branch30_14.Valid model_relativeHlawka320b0t8Branch30 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true) leaf_relativeHlawka320b0t8Branch30_14 (by decide +kernel)
private theorem leaf_relativeHlawka320b0t8Branch30_15_valid : leaf_relativeHlawka320b0t8Branch30_15.Valid model_relativeHlawka320b0t8Branch30 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0t8Branch30) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320b0t8Branch30_15 (by decide +kernel)

private theorem valid_relativeHlawka320b0t8Branch30 : tree_relativeHlawka320b0t8Branch30.Valid model_relativeHlawka320b0t8Branch30 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true) := by
  exact ⟨⟨⟨leaf_relativeHlawka320b0t8Branch30_0_valid,⟨leaf_relativeHlawka320b0t8Branch30_1_valid,leaf_relativeHlawka320b0t8Branch30_2_valid⟩⟩,⟨leaf_relativeHlawka320b0t8Branch30_3_valid,leaf_relativeHlawka320b0t8Branch30_4_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320b0t8Branch30_5_valid,⟨leaf_relativeHlawka320b0t8Branch30_6_valid,leaf_relativeHlawka320b0t8Branch30_7_valid⟩⟩,leaf_relativeHlawka320b0t8Branch30_8_valid⟩,⟨leaf_relativeHlawka320b0t8Branch30_9_valid,leaf_relativeHlawka320b0t8Branch30_10_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320b0t8Branch30_11_valid,leaf_relativeHlawka320b0t8Branch30_12_valid⟩,leaf_relativeHlawka320b0t8Branch30_13_valid⟩,leaf_relativeHlawka320b0t8Branch30_14_valid⟩,leaf_relativeHlawka320b0t8Branch30_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0t8Branch30 (p : ℝ) (hpa : (513/160 : ℝ)≤p) (hpb : p≤(257/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3320857/2850000 : ℝ) (24633869/10687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (1/4 : ℝ)*pair X 0 0 - pair X 0 1 ≤ 0) (hRegion : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).Contains X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0t8Branch30.orders model_relativeHlawka320b0t8Branch30.signs := by
    simpa only [model_relativeHlawka320b0t8Branch30,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0t8Branch30.orders model_relativeHlawka320b0t8Branch30.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0t8Branch30.orders model_relativeHlawka320b0t8Branch30.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0t8Branch30.caps j).Valid (513/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0t8Branch10_1_valid
    · exact cap_relativeHlawka320b0t8Branch10_2_valid
    · exact cap_relativeHlawka320b0t8Branch30_2_valid
    · exact cap_relativeHlawka320b0t8Branch10_4_valid
    · exact cap_relativeHlawka320b0t8Branch10_0_valid
    · exact cap_relativeHlawka320b0t8Branch30_5_valid
    · exact cap_relativeHlawka320b0t8Branch30_6_valid
    · exact cap_relativeHlawka320b0t8Branch30_7_valid
    · exact cap_relativeHlawka320b0t8Branch30_8_valid
    · exact cap_relativeHlawka320b0t8Branch10_5_valid
    · exact cap_relativeHlawka320b0t8Branch10_6_valid
  have hExtra : model_relativeHlawka320b0t8Branch30.extra.eval (chartPoint p X)≤model_relativeHlawka320b0t8Branch30.extra.bound := by
    simp only [model_relativeHlawka320b0t8Branch30,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0t8Branch30.signs i (model_relativeHlawka320b0t8Branch30.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0t8Branch30 p (513/160 : ℝ) (257/80:ℚ) (257/177:ℚ) supportGridRelative257d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative257d80n128,support_relativeHlawka320b0t8Branch30,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0t8Branch30] using hRegion) tree_relativeHlawka320b0t8Branch30 valid_relativeHlawka320b0t8Branch30
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000

private theorem expandRegion0 (X : Matrix3) :
    (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).Contains X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(1/2:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/2:ℚ),(1:ℚ),(1:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1:ℚ),(1:ℚ),(1:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) j
      a.loM=((![(0:ℚ),(1/2:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/2:ℚ),(1:ℚ),(1:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1:ℚ),(1:ℚ),(1:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion1 (X : Matrix3) :
    (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).Contains X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(1/2:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1:ℚ),(1:ℚ),(1:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(1/2:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1:ℚ),(1:ℚ),(1:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true) j
      a.loM=((![(1/2:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1:ℚ),(1:ℚ),(1:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(1/2:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1:ℚ),(1:ℚ),(1:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H
theorem solution (p : ℝ) (ha : (513/160 : ℝ)≤p) (hb : p≤(257/80 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let R : Fin 2 → Prop := ![(∀ i : Fin 3,
      (((![(0:ℚ),(1/2:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/2:ℚ),(1:ℚ),(1:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1:ℚ),(1:ℚ),(1:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(1/2:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1:ℚ),(1:ℚ),(1:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(1/2:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1:ℚ),(1:ℚ),(1:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))]
    OrderedChart p (3320857/2850000 : ℝ) (24633869/10687500 : ℝ) (709413/1000000 : ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true) →
    ((1/4 : ℝ)*pair X 0 0-pair X 0 1≤0) → R i → False := by
  intro R h he hr
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320b0t8Branch10 p ha hb X h he ((expandRegion0 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0t8Branch30 p ha hb X h he ((expandRegion1 X).mpr hr)

#print axioms solution
