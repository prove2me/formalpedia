-- Prove2me | solution 1 for Hlawka330.b1r14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:39:34.491273+00:00
-- url     : https://prove2.me/submissions/0cfb6d3c-0037-490f-ade2-ed0ff66e5151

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

def gridExponentsRelative27d8n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222767677772, 10222767677775), (10446983114162, 10446983114165), (10672633567948, 10672633567951),
  (10899706599161, 10899706599164), (11128190057612, 11128190057615), (11358072072033, 11358072072036), (11589341039764, 11589341039767),
  (11821985616969, 11821985616972), (12055994709334, 12055994709337), (12291357463227, 12291357463230), (12528063257285, 12528063257288),
  (12766101694402, 12766101694405), (13005462594100, 13005462594103), (13246135985249, 13246135985252), (13488112099129, 13488112099132),
  (13731381362802, 13731381362805), (13975934392784, 13975934392787), (14221761988995, 14221761988998), (14468855128978, 14468855128981),
  (14717204962364, 14717204962367), (14966802805575, 14966802805578), (15217640136749, 15217640136752), (15469708590881, 15469708590884),
  (15722999955157, 15722999955160), (15977506164489, 15977506164492), (16233219297218, 16233219297221), (16490131570998, 16490131571001),
  (16748235338835, 16748235338838), (17007523085287, 17007523085290), (17267987422805, 17267987422808), (17529621088217, 17529621088220),
  (17792416939346, 17792416939349), (18056367951745, 18056367951748), (18321467215570, 18321467215573), (18587707932549, 18587707932552),
  (18855083413074, 18855083413077), (19123587073388, 19123587073391), (19393212432883, 19393212432886), (19663953111480, 19663953111483),
  (19935802827110, 19935802827113), (20208755393277, 20208755393280), (20482804716708, 20482804716711), (20757944795076, 20757944795079),
  (21034169714808, 21034169714811), (21311473648960, 21311473648963), (21589850855161, 21589850855164), (21869295673630, 21869295673633),
  (22149802525249, 22149802525252), (22431365909706, 22431365909709), (22713980403692, 22713980403695), (22997640659153, 22997640659156),
  (23282341401604, 23282341401607), (23568077428485, 23568077428488), (23854843607577, 23854843607580), (24142634875459, 24142634875462),
  (24431446236017, 24431446236020), (24721272758990, 24721272758993), (25012109578571, 25012109578574), (25303951892036, 25303951892039),
  (25596794958422, 25596794958425), (25890634097239, 25890634097242), (26185464687222, 26185464687225), (26481282165114, 26481282165117),
  (26778082024488, 26778082024491)
]

def supportGridRelative27d8n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative27d8n64[i.val]!⟩

theorem supportGridValidRelative27d8n64 : supportGridRelative27d8n64.Valid (27/19:ℚ) (27/19:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0140_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0140_0_valid : cap_relativeHlawka330Band1Box0140_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0140_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0140_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0140_1_valid : cap_relativeHlawka330Band1Box0140_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0140_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0140_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(225191/100000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0140_2_valid : cap_relativeHlawka330Band1Box0140_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0140_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0140_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(1032007/50000000:ℚ),(112521/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0140_3_valid : cap_relativeHlawka330Band1Box0140_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0140_3) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0140_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954061506579/10000000000000:ℚ),(32229/1562500:ℚ),(32229/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0140_4_valid : cap_relativeHlawka330Band1Box0140_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0140_4) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0140_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1032007/50000000:ℚ),(1143849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0140_5_valid : cap_relativeHlawka330Band1Box0140_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0140_5) (p:=(67/20:ℚ)) (caps:=![⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0140_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706391/10000000000000:ℚ),(112521/50000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0140_6_valid : cap_relativeHlawka330Band1Box0140_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0140_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0140_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977014706579/10000000000000:ℚ),(1143849/100000000:ℚ),(1032007/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0140_7_valid : cap_relativeHlawka330Band1Box0140_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0140_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0140_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(225191/100000000:ℚ),(225191/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0140_8_valid : cap_relativeHlawka330Band1Box0140_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0140_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9432971963/10000000000000:ℚ),(9432971963/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0140 : ChartReplay 64 85 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n64 (by decide) (27/19:ℚ) 9223498351971433390408462964383715396749800939519308606204952073462952544212117640031394933517472700265451137311750432582806670303557509215318405044335249254687013334578165623469866411200863052465574090703705189074744602487517220550603670385899057485961405531768321983065452704256267282787597277634367214341072273283548852774244262703982185414597858792138587879282484936193933643576554674537783823705446411046222675345781203574456290671974568070509181306041507724691994775139100899704623617386468758698790250785922022304723280329410079533520562657218499159651753362490018417396264066310038604544500267509217888450897111046174385761452978579239921102870687286821655848218925097909196060893570893139602350428943186451969786683405929434970861332891434295615172367748360081975592384805896571876855445519003705014869727750588382390036191773380690385867348459940626182465710081847912888493952148008602645145329971266154803890323430685864612837947080160146053645228305071272238930592477205925000430871946491752927558379152431944049322242407210065193919729731732569614376190680566949128925917482625900917849964225363981723013581283297046147158383555510891940272500459960122282196031962653201304940324033731611286220771877613002011686268681882800762333689302420616237277809436311643460773131364612088910121910438076654300699132408748207779650882357936403518809632019632757270350875060848064810213519861520412694009199786552550125153177693962764602494507357155944104226798972297174064079212958025605905928106879720717366687794649338954006513947856465043926469175502125490540846064769860136733343064797456319586627997175036820172001504206422529874654689137546277053279908563412286071014811305775312077314452057119383792443279321916463488775134983037024109734768194645555726218441723975050448133752228415174742426733229560499536182438776937960595797224391383379951167820117750016220595783281194111316069319184751352438552547968538788721575849986881254905318767172565124025607914766861163756119546092695239880160615868154705620156305885502571451276227211980627165030034661668700306223756678448158758891208074810746217102642519539318460636827925727476506307665561014922678749094600126405557383510795835947948065915 j.val
  caps := ![cap_relativeHlawka330Band1Box0140_0,cap_relativeHlawka330Band1Box0140_1,cap_relativeHlawka330Band1Box0140_2,cap_relativeHlawka330Band1Box0140_3,cap_relativeHlawka330Band1Box0140_4,cap_relativeHlawka330Band1Box0140_5,cap_relativeHlawka330Band1Box0140_6,cap_relativeHlawka330Band1Box0140_7,cap_relativeHlawka330Band1Box0140_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0140_0 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3730727221528607703861420330486637790430897940495124981378206608115949084410612865940271572445743059632765065969827920016244975600601381174533037060046202833044620474282677812180982256625409009590691076719622840088366571648310310141353332203585792 (-1074232292400701337/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_1 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3728785917686041429670445494922620296936116264236807264500436933267652358765870924805672091112565323798866253458777236517333105960738578975337986822642743595198719054185898386763778917832152359733104273262043932870686282065190720103124781043810560 (-1073673297955666131/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_2 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3735777096396533499382270471126031052517062908800050159837861101964184870022731407365966483782580731638386393106198546516377038785738727676655400512605148856600308400851365668236629166754804577902589736242923165283926373781943038137524743253262594 (-1075686360805801263/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_3 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3735757743526519255225038128798351632329700428592632871839072663906846563344865846862984581893824147691010647352077625771952912391547369131014518092688162788654581693608598913476172647278229764215749293778060783740096580850126110140121969762763013 (-1075680792965217039/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_4 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3727271366767179718890717767529809804408217352919853103561304792381916410678422613095011567721557762009492946268808497951930973059796640001243618530897340869120992477456484944159751504187699232158236355663822378558905471547350761922682167872717057 (-536618603284508919/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_5 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3736398367803771944914719761995583707234655172316171876368342838568772762795574340644750284077237163042664907394123033206373588606545183129375074533413943040246081204635767082468304533984489390795761976882014074604180247485696370466742634654728449 (-43034610303768273/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_6 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3737172274228888426566280143612331880154478142213610743466561069950259809346269347808114276275359265529145276591367820905177017321325179611202136245616167353774883691483649845093645699102242616849876263892369637726183963229812153241047761387258119 (-1076088078762626901/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_7 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3735613026775781085490800659590014832922931375328293810109015691831250942834703764584091919954867804455803035231926858119340357065571365476608989073866393060695860334543654620855487481393610798156878874744444094497783082827400604083765232800039041 (-268909782039215397/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_8 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3735041947805308108202911627152511628580369114905220978335390154444310039496946711134211801925629835096467115649131455048329121069905929735730428485761120435447024684079037525702579156985935756582882042441588485217936747019600942726188949230321922 (-537737341549676307/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_9 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3736927172604617112843680607025085889631381245474902380235846783929669364782171170775529090311322835041800363848065234594579358683444891459294740510550940357155228451617015863276259640605737689963065637118259235269162982022041319878488803628286216 (-538008752880397317/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_10 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3736844838254530125093731058983993503369044396112015882677598813398811361576299792094060940131388144473975650463006181068913709424240935858438557950045039877149880179853925085251959330562330735988948748742586229781495632155970610624634949556121729 (-1075993802591572761/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_11 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3736238101035000584834773560734630048894745956355383511775155612931071613473176858849171583089050582745099186519805271334978111113969486347632087755527812923808793720949703804633530729934618770590844764360267776112597449110385584533605590533406981 (-537909549850014057/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_12 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3735826038580593169007449666514045805565310445655671248632946614659242764957470998585325702038666029278750843125788039360944602115616378060174546802345685350721876344526523048001846271761406560471469899511140232549519345698635227920810752030015749 (-1075700471273689461/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_13 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3736987835907797118143515020507445979402476440774672331018094742411024496116339848662496625417913868156176819157330711157780808677146596924761496755746694979198850315306564472772907005713439847291536649281590237769585903602687001237300958124835075 (-8608280029134093/2000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0140_14 : ReplayLeaf 85 9 := (decodeReplayLeaf 16 3737164460149474483232497338201640314305222087059523799098097551743354307098924547544033563886327569344324805508954894929618873301071956859491353914116186401767326206457617256594649104362238008853103531178697065209796737631626960891500233809723652 (-43043433730420797/10000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0140 : ChartTree 85 9 :=
  .split 1 true
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band1Box0140_0)
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band1Box0140_1)
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band1Box0140_2)
          (.leaf leaf_relativeHlawka330Band1Box0140_3))))
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band1Box0140_4)
          (.leaf leaf_relativeHlawka330Band1Box0140_5))
        (.leaf leaf_relativeHlawka330Band1Box0140_6))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band1Box0140_7)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0140_8)
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band1Box0140_9)
              (.leaf leaf_relativeHlawka330Band1Box0140_10))))
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band1Box0140_11)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0140_12)
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band1Box0140_13)
              (.leaf leaf_relativeHlawka330Band1Box0140_14))))))

private def supportIndex_relativeHlawka330Band1Box0140 {n : ℕ} (start : ℕ) (h : start+n≤85)
    (j : Fin n) : Fin 85 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0140_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0140.support (supportIndex_relativeHlawka330Band1Box0140 0 (by decide) j)).witness).Valid supportGridRelative27d8n64 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0140_through85 : ∀ j : Fin 21, ((model_relativeHlawka330Band1Box0140.support (supportIndex_relativeHlawka330Band1Box0140 64 (by decide) j)).witness).Valid supportGridRelative27d8n64 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0140 : ∀ j, ((model_relativeHlawka330Band1Box0140.support j).witness).Valid supportGridRelative27d8n64 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0140 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0140_through64 a
    rwa [hEq] at hValid
  by_cases ht85 : j.val<85
  · let a : Fin 21 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0140 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0140_through85 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0140_0_valid : leaf_relativeHlawka330Band1Box0140_0.Valid model_relativeHlawka330Band1Box0140 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0140_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_1_valid : leaf_relativeHlawka330Band1Box0140_1.Valid model_relativeHlawka330Band1Box0140 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0140_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_2_valid : leaf_relativeHlawka330Band1Box0140_2.Valid model_relativeHlawka330Band1Box0140 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0140_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_3_valid : leaf_relativeHlawka330Band1Box0140_3.Valid model_relativeHlawka330Band1Box0140 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0140_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_4_valid : leaf_relativeHlawka330Band1Box0140_4.Valid model_relativeHlawka330Band1Box0140 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0140_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_5_valid : leaf_relativeHlawka330Band1Box0140_5.Valid model_relativeHlawka330Band1Box0140 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0140_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_6_valid : leaf_relativeHlawka330Band1Box0140_6.Valid model_relativeHlawka330Band1Box0140 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0140_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_7_valid : leaf_relativeHlawka330Band1Box0140_7.Valid model_relativeHlawka330Band1Box0140 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0140_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_8_valid : leaf_relativeHlawka330Band1Box0140_8.Valid model_relativeHlawka330Band1Box0140 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0140_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_9_valid : leaf_relativeHlawka330Band1Box0140_9.Valid model_relativeHlawka330Band1Box0140 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0140_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_10_valid : leaf_relativeHlawka330Band1Box0140_10.Valid model_relativeHlawka330Band1Box0140 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0140_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_11_valid : leaf_relativeHlawka330Band1Box0140_11.Valid model_relativeHlawka330Band1Box0140 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0140_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_12_valid : leaf_relativeHlawka330Band1Box0140_12.Valid model_relativeHlawka330Band1Box0140 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0140_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_13_valid : leaf_relativeHlawka330Band1Box0140_13.Valid model_relativeHlawka330Band1Box0140 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0140_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0140_14_valid : leaf_relativeHlawka330Band1Box0140_14.Valid model_relativeHlawka330Band1Box0140 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0140) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0140_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0140 : tree_relativeHlawka330Band1Box0140.Valid model_relativeHlawka330Band1Box0140 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band1Box0140_0_valid,⟨leaf_relativeHlawka330Band1Box0140_1_valid,⟨leaf_relativeHlawka330Band1Box0140_2_valid,leaf_relativeHlawka330Band1Box0140_3_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0140_4_valid,leaf_relativeHlawka330Band1Box0140_5_valid⟩,leaf_relativeHlawka330Band1Box0140_6_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0140_7_valid,⟨leaf_relativeHlawka330Band1Box0140_8_valid,⟨leaf_relativeHlawka330Band1Box0140_9_valid,leaf_relativeHlawka330Band1Box0140_10_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band1Box0140_11_valid,⟨leaf_relativeHlawka330Band1Box0140_12_valid,⟨leaf_relativeHlawka330Band1Box0140_13_valid,leaf_relativeHlawka330Band1Box0140_14_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0140 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0140.orders model_relativeHlawka330Band1Box0140.signs := by
    simpa only [model_relativeHlawka330Band1Box0140,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0140.orders model_relativeHlawka330Band1Box0140.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0140.orders model_relativeHlawka330Band1Box0140.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0140.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0140_0_valid
    · exact cap_relativeHlawka330Band1Box0140_1_valid
    · exact cap_relativeHlawka330Band1Box0140_2_valid
    · exact cap_relativeHlawka330Band1Box0140_3_valid
    · exact cap_relativeHlawka330Band1Box0140_4_valid
    · exact cap_relativeHlawka330Band1Box0140_5_valid
    · exact cap_relativeHlawka330Band1Box0140_6_valid
    · exact cap_relativeHlawka330Band1Box0140_7_valid
    · exact cap_relativeHlawka330Band1Box0140_8_valid
  have hExtra : model_relativeHlawka330Band1Box0140.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0140.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0140,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0140.signs i (model_relativeHlawka330Band1Box0140.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0140 p (67/20 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n64,support_relativeHlawka330Band1Box0140,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0140 valid_relativeHlawka330Band1Box0140
private def model_relativeHlawka330Band1Box0141 : ChartReplay 64 96 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative27d8n64 (by decide) (27/19:ℚ) 5587453328879979510252616627116408506726096267392593228578474413068295696786687722851276497674363112392650319794972175187707952969032228704648301534295739082674767915248066688505222204320613184298714649952745794280914773148802261148755156899754526731014428852662763733553446015157873233558914509225134703409064902549618281972170445722101775270872686113123120656770629113251062133348547371199707881916072946747249602177040310799496914129283315831234708171474982087863462763900143294836002422017711058464402483436324899309370617184679564865862210245888434106804266302241157044673149515226998020578481557289679768141891833658328255236803502154155878925280730403222102739567890596323740083886008139534145139094996497637487646295996538210766839888419744903438072120493076760134227085235436799232539889763323372480412177415838928470051216783103805265399699353792674388660489812093823298442397493388040297108556039589621102442598943265162154214388938438858503384780769544036219776157206927725622867560454812497365804133135130224048069243909976001186521965361706191157262563377129055645807535904766765991700439661187813399346685924189715052257889478698342045866746199807632499960493186691034848924897703221502697396054652906641711128753215735910538945901552387161347174052630757000483818918373914630532267646859625259575020218208441223242236509402836496712308082478206425070828425588787432200044485198309805322161637961026920143865198727569008341401665686043059704752645024308340306603345805654167733029881212419464034402855284361288575199846787265268552337700308319010839654091123794777743649230566475137008490197495072674711927449108224113608722121490861223706603107949595265389964677590075986016813813530609917545279350323170316762824018468314863562193345408980356786755384992068644491113085255526074825169448699627378756243539533896655313969825521415238278631302761015818129328123754581602060825717057200386335979876978570009671586123444014422602292667609091390270754789796188383329535664261306831859175216833474971074168885983710965896488302016583692601824593396628139035845232878768757868606981071477683764989279588676098210892623740419356447177321065558768403869120171842288262351485747923456962822633757723573560855533780875739542915622753957359340759368626906217363985846234940529402650441900795742827122256658520125666807544622579107766429190739348877492361353068575851449492130028123199522301975200474829879708661875215973674013035746079251635667798865407210526512231764181341283793 j.val
  caps := ![cap_relativeHlawka330Band1Box0140_8,cap_relativeHlawka330Band1Box0140_2,cap_relativeHlawka330Band1Box0140_3,cap_relativeHlawka330Band1Box0140_1,cap_relativeHlawka330Band1Box0140_5,cap_relativeHlawka330Band1Box0140_7,cap_relativeHlawka330Band1Box0140_6,cap_relativeHlawka330Band1Box0140_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0141_0 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3736056189266253362062123416656771998542358605701786542668711426803375229473389189030462335125168769079977673687682723661717968815674843918916837886196366681148795394759300658948663062295297698188637540123704415604564472316838994085467798576840835 (-43030669020430323/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_1 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3736055850656145417917986631283452982310248913754277508946108804182664747053033359535007890281109911996446229951962500717997775679212208585824876649332153831990729565323797459078125307080360697811468614021021272222391178708717115618521070659731584 (-2689416541141533/625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_2 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3735939186450501709845016927579684632572313095476664514545160527541237379262379508002715179841501726406716074284828405135719359231062222501537430275534494400321476727028194651177872452793400943923908874461619825968156434744239456683856427248980099 (-537866518191933597/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_3 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3735938978075050792457083123551117358812941361404931963044872468859080385585747545139127346979507030360670776968433401946617355412551734491945365881336432342648536634944111645966246993746548415631769654395644513738181593797648816761155745819324544 (-1075732979240610681/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_4 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3727562337037607548882692198146108813122274197930250793095831855305442924329488260563125006322758097333455646640029694187306079533880838423421001009617827815522424367856750193130647605951384809067539532375585698008516257872117585672743787876143235 (-536660495160354693/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_5 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3735901730963179053487486580741113788210854020747693371219682108180736863954437760430766790927428820584893579109823217898989713835045783013563943349357568961559355196127568386393669703426979307746303041212312012996615029659388381501754150097801347 (-21514444909788789/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_6 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3735901418400003139252190456980230439173098965067231902453185688929504464108321166336805487173924599544103182403852640506488388291192373582695030422858847961503289523896622965459315018857125328725620870247453974013007891051183162182367500111249536 (-1075722156426287139/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_7 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3727882896622082278999876630878527216229819666307655745976567819896816333970137290283704455623079340504142619461449107500002967402689570208991531348312144551781069404080519226480419176874625681234030311115714279727263720886076349409282399530795139 (-536706654419237931/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_8 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3736094764771624876446927812272890116375597704103045463356477670706738593283018463688177358796828190137671482655134985248973412122202495881682262281573541930955850719256580364970930809835182904462240717595661181932995787507526461665085139455131777 (-67236113627406591/15625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_9 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3736006257298801317540436943271731326523628145584907074698751608085503468337756300274807781138438628227588864438323765767028322139510007910665859220751813626876236672082126853829863604029743148611012199147987323467475873954679984535883112892915841 (-1075752367064807469/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_10 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3736579836774685214005692812716958824923101216938873923669980192029620535663394862723385990453657494085942437517260093646090460008853872806190819720270640636382921653654279793757938217801476196576996455110099520516553404176762060982726687352946951 (-215183497197385341/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_11 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3731780611527414045703926135912672101348812190088956708806105782470460839848822795665802534527625869613227019926222938224793103776239425195456374276254176169929707955029275639946556162535359241738446240432479419535853617977331244775767669712879879 (-134316951179202999/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_12 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3736691447875641784214875091409504554523360454991805578839423902275377780981844791639710411877568082453464325999231814613896971221517178441910770039498362274445705083721865039363034240901874888996706144575904052479391390388237643906259644561490183 (-1075949634905628939/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_13 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3731956871112052450032567267811456165039481622281894641086688459743691696470380158460263708771818451771368591833616563252465485910211304785139806347033771585243030797793757162692525496488907492115649434345097802044343080737186224137026796094226695 (-214917269962204239/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_14 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3736591323471423364695850575188439701755077727862341922931364324952137167563126822976904998021685507012882491674106403866064049708600313776728573317065667557537543624925263232149211852725165715043763373539585407446368795295237279242713242937065733 (-134490102630655191/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_15 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3736701684319674235690497817193165097560458234342843798166188814361392976598606907967141727606005376075941122632720387677095328556898596400675285152142758438306406489527063545675913338615392200298314925328444435401641613887360593970083766867501185 (-1075952586995535321/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_16 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3737028521214610672888741067056044013931281895093520903004701178673867490691592368102851545591007069445179635877677259502809694132216033922013447800808489144801517989261748058477972007418178115757212973889880610017089863295317331360889150204543239 (-269011679698854561/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_17 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3732910240894365924910319193777376001786895483697625587548028788309268109625292335793802075742746079263797562128512061258822914510407414268235262641017854535183703076648545418766512204582745680584437883550765380769860504720798817141970970176127239 (-537430450174273557/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0141_18 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3735848230566128336623865645263450005375758103387438004401508889270606525924902613755216800203597463435905433586078451880406745982960646817909975442678159675148623064403761383094924388383403170811446922400994609685694981246811496775982454191685893 (-537853419438595239/125000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0141 : ChartTree 96 8 :=
  .split 0 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0141_0)
            (.leaf leaf_relativeHlawka330Band1Box0141_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0141_2)
            (.leaf leaf_relativeHlawka330Band1Box0141_3)))
        (.leaf leaf_relativeHlawka330Band1Box0141_4))
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band1Box0141_5)
          (.leaf leaf_relativeHlawka330Band1Box0141_6))
        (.leaf leaf_relativeHlawka330Band1Box0141_7)))
    (.split 1 true
      (.split 2 false
        (.split 0 false
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0141_8)
            (.leaf leaf_relativeHlawka330Band1Box0141_9))
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band1Box0141_10)
              (.leaf leaf_relativeHlawka330Band1Box0141_11))
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band1Box0141_12)
              (.leaf leaf_relativeHlawka330Band1Box0141_13))))
        (.leaf leaf_relativeHlawka330Band1Box0141_14))
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band1Box0141_15)
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band1Box0141_16)
            (.leaf leaf_relativeHlawka330Band1Box0141_17)))
        (.leaf leaf_relativeHlawka330Band1Box0141_18)))

private def supportIndex_relativeHlawka330Band1Box0141 {n : ℕ} (start : ℕ) (h : start+n≤96)
    (j : Fin n) : Fin 96 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0141_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0141.support (supportIndex_relativeHlawka330Band1Box0141 0 (by decide) j)).witness).Valid supportGridRelative27d8n64 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0141_through96 : ∀ j : Fin 32, ((model_relativeHlawka330Band1Box0141.support (supportIndex_relativeHlawka330Band1Box0141 64 (by decide) j)).witness).Valid supportGridRelative27d8n64 (27/19:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0141 : ∀ j, ((model_relativeHlawka330Band1Box0141.support j).witness).Valid supportGridRelative27d8n64 (27/19:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0141 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0141_through64 a
    rwa [hEq] at hValid
  by_cases ht96 : j.val<96
  · let a : Fin 32 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0141 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0141_through96 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0141_0_valid : leaf_relativeHlawka330Band1Box0141_0.Valid model_relativeHlawka330Band1Box0141 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0141_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_1_valid : leaf_relativeHlawka330Band1Box0141_1.Valid model_relativeHlawka330Band1Box0141 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0141_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_2_valid : leaf_relativeHlawka330Band1Box0141_2.Valid model_relativeHlawka330Band1Box0141 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0141_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_3_valid : leaf_relativeHlawka330Band1Box0141_3.Valid model_relativeHlawka330Band1Box0141 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0141_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_4_valid : leaf_relativeHlawka330Band1Box0141_4.Valid model_relativeHlawka330Band1Box0141 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0141_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_5_valid : leaf_relativeHlawka330Band1Box0141_5.Valid model_relativeHlawka330Band1Box0141 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0141_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_6_valid : leaf_relativeHlawka330Band1Box0141_6.Valid model_relativeHlawka330Band1Box0141 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0141_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_7_valid : leaf_relativeHlawka330Band1Box0141_7.Valid model_relativeHlawka330Band1Box0141 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0141_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_8_valid : leaf_relativeHlawka330Band1Box0141_8.Valid model_relativeHlawka330Band1Box0141 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band1Box0141_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_9_valid : leaf_relativeHlawka330Band1Box0141_9.Valid model_relativeHlawka330Band1Box0141 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0141_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_10_valid : leaf_relativeHlawka330Band1Box0141_10.Valid model_relativeHlawka330Band1Box0141 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band1Box0141_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_11_valid : leaf_relativeHlawka330Band1Box0141_11.Valid model_relativeHlawka330Band1Box0141 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0141_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_12_valid : leaf_relativeHlawka330Band1Box0141_12.Valid model_relativeHlawka330Band1Box0141 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0141_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_13_valid : leaf_relativeHlawka330Band1Box0141_13.Valid model_relativeHlawka330Band1Box0141 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0141_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_14_valid : leaf_relativeHlawka330Band1Box0141_14.Valid model_relativeHlawka330Band1Box0141 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0141_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_15_valid : leaf_relativeHlawka330Band1Box0141_15.Valid model_relativeHlawka330Band1Box0141 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0141_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_16_valid : leaf_relativeHlawka330Band1Box0141_16.Valid model_relativeHlawka330Band1Box0141 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0141_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_17_valid : leaf_relativeHlawka330Band1Box0141_17.Valid model_relativeHlawka330Band1Box0141 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0141_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0141_18_valid : leaf_relativeHlawka330Band1Box0141_18.Valid model_relativeHlawka330Band1Box0141 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0141) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0141_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0141 : tree_relativeHlawka330Band1Box0141.Valid model_relativeHlawka330Band1Box0141 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0141_0_valid,leaf_relativeHlawka330Band1Box0141_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0141_2_valid,leaf_relativeHlawka330Band1Box0141_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0141_4_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0141_5_valid,leaf_relativeHlawka330Band1Box0141_6_valid⟩,leaf_relativeHlawka330Band1Box0141_7_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0141_8_valid,leaf_relativeHlawka330Band1Box0141_9_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0141_10_valid,leaf_relativeHlawka330Band1Box0141_11_valid⟩,⟨leaf_relativeHlawka330Band1Box0141_12_valid,leaf_relativeHlawka330Band1Box0141_13_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0141_14_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0141_15_valid,⟨leaf_relativeHlawka330Band1Box0141_16_valid,leaf_relativeHlawka330Band1Box0141_17_valid⟩⟩,leaf_relativeHlawka330Band1Box0141_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0141 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0141.orders model_relativeHlawka330Band1Box0141.signs := by
    simpa only [model_relativeHlawka330Band1Box0141,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0141.orders model_relativeHlawka330Band1Box0141.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0141.orders model_relativeHlawka330Band1Box0141.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0141.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0140_8_valid
    · exact cap_relativeHlawka330Band1Box0140_2_valid
    · exact cap_relativeHlawka330Band1Box0140_3_valid
    · exact cap_relativeHlawka330Band1Box0140_1_valid
    · exact cap_relativeHlawka330Band1Box0140_5_valid
    · exact cap_relativeHlawka330Band1Box0140_7_valid
    · exact cap_relativeHlawka330Band1Box0140_6_valid
    · exact cap_relativeHlawka330Band1Box0140_4_valid
  have hExtra : model_relativeHlawka330Band1Box0141.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0141.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0141,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0141.signs i (model_relativeHlawka330Band1Box0141.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0141 p (67/20 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridRelative27d8n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative27d8n64,support_relativeHlawka330Band1Box0141,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0141 valid_relativeHlawka330Band1Box0141
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(27/8 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0140 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0141 p ha hb X h he ht

#print axioms solution
