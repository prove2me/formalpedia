-- Prove2me | solution 1 for Hlawka330.b3r2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:44:04.347559+00:00
-- url     : https://prove2.me/submissions/5d7660d6-2fbd-4163-8254-6d068bf1af6c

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

def gridExponentsRelative553d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220560396016, 10220560396019), (10442506641628, 10442506641631), (10665826248362, 10665826248365),
  (10890507025590, 10890507025593), (11116537069136, 11116537069139), (11343904750479, 11343904750482), (11572598706505, 11572598706508),
  (11802607829794, 11802607829797), (12033921259379, 12033921259382), (12266528371968, 12266528371971), (12500418773591, 12500418773594),
  (12735582291650, 12735582291653), (12972008967348, 12972008967351), (13209689048465, 13209689048468), (13448612982474, 13448612982477),
  (13688771409971, 13688771409974), (13930155158395, 13930155158398), (14172755236035, 14172755236038), (14416562826296, 14416562826299),
  (14661569282212, 14661569282215), (14907766121200, 14907766121203), (15155145020029, 15155145020032), (15403697810009, 15403697810012),
  (15653416472368, 15653416472371), (15904293133830, 15904293133833), (16156320062361, 16156320062364), (16409489663093, 16409489663096),
  (16663794474407, 16663794474410), (16919227164166, 16919227164169), (17175780526102, 17175780526105), (17433447476329, 17433447476332),
  (17692221050003, 17692221050006), (17952094398093, 17952094398096), (18213060784284, 18213060784287), (18475113581983, 18475113581986),
  (18738246271445, 18738246271448), (19002452436992, 19002452436995), (19267725764338, 19267725764341), (19534060038004, 19534060038007),
  (19801449138831, 19801449138834), (20069887041568, 20069887041571), (20339367812549, 20339367812552), (20609885607451, 20609885607454),
  (20881434669125, 20881434669128), (21154009325495, 21154009325498), (21427603987534, 21427603987537), (21702213147302, 21702213147305),
  (21977831376047, 21977831376050), (22254453322369, 22254453322372), (22532073710441, 22532073710444), (22810687338291, 22810687338294),
  (23090289076128, 23090289076131), (23370873864728, 23370873864731), (23652436713869, 23652436713872), (23934972700810, 23934972700813),
  (24218476968819, 24218476968822), (24502944725744, 24502944725747), (24788371242626, 24788371242629), (25074751852355, 25074751852358),
  (25362081948364, 25362081948367), (25650356983358, 25650356983361), (25939572468087, 25939572468090), (26229723970146, 26229723970149),
  (26520807112814, 26520807112817)
]

def supportGridRelative553d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative553d160n64[i.val]!⟩

theorem supportGridValidRelative553d160n64 : supportGridRelative553d160n64.Valid (553/393:ℚ) (553/393:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0020_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0020_0_valid : cap_relativeHlawka330Band3Box0020_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0020_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0020_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0020_1_valid : cap_relativeHlawka330Band3Box0020_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0020_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0020_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(967937/100000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0020_2_valid : cap_relativeHlawka330Band3Box0020_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0020_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0020_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(44381/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0020_3_valid : cap_relativeHlawka330Band3Box0020_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0020_3) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0020_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(967413/100000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0020_4_valid : cap_relativeHlawka330Band3Box0020_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0020_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0020_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9960506778503/10000000000000:ℚ),(1757301/100000000:ℚ),(1757301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0020_5_valid : cap_relativeHlawka330Band3Box0020_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0020_5) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0020_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(967413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0020_6_valid : cap_relativeHlawka330Band3Box0020_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0020_6) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0020_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0020_7_valid : cap_relativeHlawka330Band3Box0020_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0020_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0020 : ChartReplay 64 87 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative553d160n64 (by decide) (553/393:ℚ) 122723131228259192267612206059945254922773400764795350994979586254103212431046527111950906421372775667913970680915726493112025647037425305729030646547346312301696079161571028844183408704267701640221454015960811358439110861375824058270987253588307982826550822010315409012847181235516442338971097667083842056318583903790645877601683009760732268067786779440571651923569189422884691613670312059901466076247736725343117559379904334403599403047408085665361542661728440522573027731906960222959693647036842933294129659498733809602912901518834132375342930870168963757982773569090531637264092962769666632608468803781364405531923926282622824111773118319978108060654119574757084916980557659988604809383599094201253019701822288447616675740219503057707579189922069088925104532330460345460204350608053356235721208162631499109848983078103507063938433535803966887836604411294977758069426074012940507274626498369972861355591153996010134126866501036954728017236739029385608507430578068003757585127395454162355877369956466507614765542761980759146417219890011595224523077057061052392136013591568892055976795715541393078101156650784676086688939801693070476243275342692991697413602515509994436109673054898431087070483695721383440397295420130339487471390213265688431151371153827432896481285561244217630967941383384158687242709655679215673409722634398761257649170060469959931110568030438055471321318579349052314997420469600073295801707156385611466357521759676801587623320401847849531225326637499243470735647198790017262232118070794983914945427352791587615706404609086946587111193290889912155153499819061776418957038482408446581291397145355143287080164249383382370186677734550265429530452154345833431479765275561416388229462353762228352900161376961632569832749839769184383702608818454480063764229845401911979087956790607316395857765696383977246952630226726056611031498174260214129201583471219739079121029836655029771914234169900381703314450354325284756575677888577772760699973609569435016241461188225899761905404477455508028144145761628402251410975829977674781496690467792682959681537209026842927027281090528416169610938546147952541384543712674033498823724620143020847746331281466135694403380695398268075088349816362107258556540645597666220044387399255853752664623837755761447901 j.val
  caps := ![cap_relativeHlawka330Band3Box0020_0,cap_relativeHlawka330Band3Box0020_1,cap_relativeHlawka330Band3Box0020_2,cap_relativeHlawka330Band3Box0020_3,cap_relativeHlawka330Band3Box0020_4,cap_relativeHlawka330Band3Box0020_5,cap_relativeHlawka330Band3Box0020_6,cap_relativeHlawka330Band3Box0020_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0020_0 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3930387968396299702403584767339709169062477129872398561035712376027429486731568640218231378046763591830089319774888385981041019726450840425881844725096423672317028454928406685590860954994074670403912311223217224956104406680307065671708484282548353 (-1131722954141708739/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0020_1 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3928967056195743486051727285412005632907649904229342905943407331722777622335483230929249918986870680708640532759243431245204680618600990075252463988172493932456399888571244404872928626183644666685184809616854836336755209728629990849670016860717185 (-1131313805643379821/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0020_2 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3929037877802160961188393885105343093335384633318836378642218153805766631895993435613624636873562401782761583211144344766494560545379683412878365182868071058602456533310924677244988811113979298329791811457730623808916144140044889056349141118324865 (-1131334225618604343/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0020_3 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3929106850076451165643543456385851829102438572390277174264507113387080813890674460976219106660070190704531242925653695093262845453848506385755024109011894129309027491898463554801411448391274350670765573482135862859376403568769546688556369502556289 (-1131354091359500757/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0020_4 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3930003359407565602414438074196960311598971874519607085515093841901149394645764825269564475862892967876627636749596888373375524432917605878008954483528224938053165180942523830383611424497836180985232597961380297883304463667155677349387463893680387 (-565806099830151843/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0020_5 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3929054730166762810109987466274212599061625686815531300547361248175020910337343466887515930788794127643996782154045528608975496872203470114606289290046837390058064715665396252154314782409286909311860905090159392148715260582766989657775381387641091 (-22626781600836111/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0020_6 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3928861383795140614450030407746635801414241746147377420221541070585389905491892307922119355639706269914561637224039489683429372264787410228611510629348424984586886769706291212096433950560794252901547781337185229567323079939478042455549222142836995 (-1131283430712966879/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0020_7 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3929922145075527639729105901772756973997848144305311735618350724381205818604202792138072416755740934994802311403931156998210678177982646405257916808194745309421995113947353858836369868178176337068356822691088103951958701828491342201323218357158149 (-452635541842207053/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0020_8 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3930383410183308753742803922528978968712971850345311766689201735468806622318365681126107923204413834269704857904181833700693241607137389430333891735962346180944434531913825601445929651941090136518582016297621932937488730072632242666476390386204933 (-2263443316555938009/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0020_9 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3930517265363662639551219742049629226377497529716606927058991394264637630979504381943876828594301294660230293447670838262494062956038524611060178530510510445020969538578687053344081429953171245740878013387482009059289229837154733793137446842499334 (-35367506204977851/7812500000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0020_10 : ReplayLeaf 87 8 := (decodeReplayLeaf 16 3929862393414946090382148698991586509469297451931071240119459968680923367026328566921501002892213574732065216657469364137803193050073224958911101316254275068836278777089420596507980549278906225696603973201186861756683050632644358998908083282870535 (-2263143246243852747/500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0020 : ChartTree 87 8 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band3Box0020_0)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0020_1)
            (.leaf leaf_relativeHlawka330Band3Box0020_2)))
        (.leaf leaf_relativeHlawka330Band3Box0020_3))
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0020_4)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0020_5)
              (.leaf leaf_relativeHlawka330Band3Box0020_6)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0020_7)
            (.leaf leaf_relativeHlawka330Band3Box0020_8)))
        (.leaf leaf_relativeHlawka330Band3Box0020_9)))
    (.leaf leaf_relativeHlawka330Band3Box0020_10)

private def supportIndex_relativeHlawka330Band3Box0020 {n : ℕ} (start : ℕ) (h : start+n≤87)
    (j : Fin n) : Fin 87 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0020_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0020.support (supportIndex_relativeHlawka330Band3Box0020 0 (by decide) j)).witness).Valid supportGridRelative553d160n64 (553/393:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0020_through87 : ∀ j : Fin 23, ((model_relativeHlawka330Band3Box0020.support (supportIndex_relativeHlawka330Band3Box0020 64 (by decide) j)).witness).Valid supportGridRelative553d160n64 (553/393:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0020 : ∀ j, ((model_relativeHlawka330Band3Box0020.support j).witness).Valid supportGridRelative553d160n64 (553/393:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0020 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0020_through64 a
    rwa [hEq] at hValid
  by_cases ht87 : j.val<87
  · let a : Fin 23 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0020 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0020_through87 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0020_0_valid : leaf_relativeHlawka330Band3Box0020_0.Valid model_relativeHlawka330Band3Box0020 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0020) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0020_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0020_1_valid : leaf_relativeHlawka330Band3Box0020_1.Valid model_relativeHlawka330Band3Box0020 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0020) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0020_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0020_2_valid : leaf_relativeHlawka330Band3Box0020_2.Valid model_relativeHlawka330Band3Box0020 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0020) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0020_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0020_3_valid : leaf_relativeHlawka330Band3Box0020_3.Valid model_relativeHlawka330Band3Box0020 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0020) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0020_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0020_4_valid : leaf_relativeHlawka330Band3Box0020_4.Valid model_relativeHlawka330Band3Box0020 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0020) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0020_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0020_5_valid : leaf_relativeHlawka330Band3Box0020_5.Valid model_relativeHlawka330Band3Box0020 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0020_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0020_6_valid : leaf_relativeHlawka330Band3Box0020_6.Valid model_relativeHlawka330Band3Box0020 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0020) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0020_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0020_7_valid : leaf_relativeHlawka330Band3Box0020_7.Valid model_relativeHlawka330Band3Box0020 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0020) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0020_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0020_8_valid : leaf_relativeHlawka330Band3Box0020_8.Valid model_relativeHlawka330Band3Box0020 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0020) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0020_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0020_9_valid : leaf_relativeHlawka330Band3Box0020_9.Valid model_relativeHlawka330Band3Box0020 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0020) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0020_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0020_10_valid : leaf_relativeHlawka330Band3Box0020_10.Valid model_relativeHlawka330Band3Box0020 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0020) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band3Box0020_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0020 : tree_relativeHlawka330Band3Box0020.Valid model_relativeHlawka330Band3Box0020 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0020_0_valid,⟨leaf_relativeHlawka330Band3Box0020_1_valid,leaf_relativeHlawka330Band3Box0020_2_valid⟩⟩,leaf_relativeHlawka330Band3Box0020_3_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0020_4_valid,⟨leaf_relativeHlawka330Band3Box0020_5_valid,leaf_relativeHlawka330Band3Box0020_6_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0020_7_valid,leaf_relativeHlawka330Band3Box0020_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0020_9_valid⟩⟩,leaf_relativeHlawka330Band3Box0020_10_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0020 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(553/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0020.orders model_relativeHlawka330Band3Box0020.signs := by
    simpa only [model_relativeHlawka330Band3Box0020,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0020.orders model_relativeHlawka330Band3Box0020.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0020.orders model_relativeHlawka330Band3Box0020.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0020.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0020_0_valid
    · exact cap_relativeHlawka330Band3Box0020_1_valid
    · exact cap_relativeHlawka330Band3Box0020_2_valid
    · exact cap_relativeHlawka330Band3Box0020_3_valid
    · exact cap_relativeHlawka330Band3Box0020_4_valid
    · exact cap_relativeHlawka330Band3Box0020_5_valid
    · exact cap_relativeHlawka330Band3Box0020_6_valid
    · exact cap_relativeHlawka330Band3Box0020_7_valid
  have hExtra : model_relativeHlawka330Band3Box0020.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0020.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0020,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0020.signs i (model_relativeHlawka330Band3Box0020.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0020 p (69/20 : ℝ) (553/160:ℚ) (553/393:ℚ) supportGridRelative553d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative553d160n64,support_relativeHlawka330Band3Box0020,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0020 valid_relativeHlawka330Band3Box0020
private def cap_relativeHlawka330Band3Box0021_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(44381/25000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0021_8_valid : cap_relativeHlawka330Band3Box0021_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0021_8) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0021 : ChartReplay 64 83 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative553d160n64 (by decide) (553/393:ℚ) 3212931175587966402871914321693352092027944411737638413883764955907287823488735422486016682042847050092075234924404293897350222917452995810818295362383067679538855732546608903344021145619559615986445376133280202947722953694918891622801207999236320908173257301880403102379490685703684137335984114876942221667220071889467488144179666945124469278729165539657959598809786049638060092027325709242529617428937277238184647104641548236871106455204499882931645670157822897925668061067889828174381436873399004361360669577766933362067117176028958980427439929820153394765054093527927664256248604208174775259604826702162311124244592768266760359096306824323756102958016953923290023040440052146954056503166983996466655774719887815704305124602633823069490487050879920164572327512763798306433366964079011313784156655904334408341067244792879517195499513561310023403032037964284889586044228870376572529967328400621933096218888756929970256972766356716415431162918096179771629758123547898607349649270927109215359358951762111887467559135077567530545103348360692659828108400851127547753012028868832925923898301096038335259936345955569868233693994245408176334018184719640820747950144836567941743368246971383477571402312826516884170124920197227959567328527392448427610582323426674169798176291448724392641899750385526423103386965675464230276993314397387887080116104609102103337210229416266856205931955061645551940592182989205075356059831835662541646991582111962911544326003147800436048221104624953865900435467354435332543113008518707375745213065568745645855174867908840501022771108431142671577865224495770095266881421980013383882951363353328757128599252082120639870929552810192082773830238365148801500342184957595796944319555887185000026407031898097439157900699661051848499077532243109651094419776030032334218735845652741265053486478136414934238485723513039165595929156772028570012551638413126315375778902315532846757015038818579504842913965110290845278718508780723202383634109821260748790587396332504707617207636709420177254969553460020781905839606702848029368216347596972624342215337113984563578111872668221203077426182329953383984809655817951678924214018630892776489006369 j.val
  caps := ![cap_relativeHlawka330Band3Box0020_7,cap_relativeHlawka330Band3Box0020_0,cap_relativeHlawka330Band3Box0020_1,cap_relativeHlawka330Band3Box0020_3,cap_relativeHlawka330Band3Box0020_2,cap_relativeHlawka330Band3Box0020_5,cap_relativeHlawka330Band3Box0020_4,cap_relativeHlawka330Band3Box0020_6,cap_relativeHlawka330Band3Box0021_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0021_0 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3930411749244648373864151505713179760188438654278400962800258677485008030838388717174167261230260349507339947077810789761156372916246139300006063700941603754084756589129897200829296852304576668975399050092885604911019611870596332154207230093132032 (-1131729815632351803/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0021_1 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3929546027386423593713465792863954702239413464148275391821658753579677070478504829854414749802838969238804916141570300752479938834898324325847573514366585063604367840006671794368349576084691243687452694399951464531927179469879564470803017193455874 (-1131480518780069607/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0021_2 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3926082957625003357724433960743832045081558084343971158366767267505834314535980464632743591512044515175395889118677992318570370414113738264726927353903501012021154069918170476764575945020838262708161409731498132690578351687953241088617338849652864 (-45219334338242493/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0021_3 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3930158520977787124020454027889998361770945845756359437920230493044804655017250602395035755583136238634933463822857822141937039549122360152536927985963269155622493389228548008514371061762885994022047437367571144294313598869307295137936869308727554 (-45266276476334253/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0021_4 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3927345426341984227107152968121129149229050393504917216273619516747115234641170321896666970891816163688640945168304407706532046223237800350201065800618451056034768613464309788307329124706771730540940903599268358776398401493150466999345189888970880 (-1130846868000531089/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0021_5 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3929069576917648869563104518855335160083108857536308668350876165018139092879361644631379887913266861094406811649181865560942447495232781789051372130948612235582298947376584265372544762940135714995598243246878143903822826409388213573053974211166468 (-2262686698655853669/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0021_6 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3929569912422497424519344678094424430440863402294189355343978261849133659063183036371293543307568314063566842374312681498573501836424905085518333200601132793095785969665714304604849167940077352755303824546285787578154947987810174951744553637347588 (-141435926247978921/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0021_7 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3930245153071551980635153692480944466389484127195065586137034825300811291800187236056169553373409270840925476374910044026436721000285278882109881369405114584900066828927958848449926515430342547340281665748910805312433265054097183692356709799886978 (-1131681828415958011/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0021_8 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3928633264770128383011434726079666567754988676989277006045496372260768077524335908514571664974453348523469476878578858570371318530349202591764977870914141292843572760533132384636586369695398142769946726781872097089347007132331443812227372869976321 (-141402213249300679/31250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0021_9 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3929273211827165086283952970515935684978208373201844121102477147873271904831422973615446600626798419516818733347762698930142161650123538550048077301795555009893697822243933402149763225822787141651661445270985330574697860847464388018848254047256833 (-2262803961480393041/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0021_10 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3929850437873442636355632060460660838952806637267590610978838639240614182700075849663342306299324057105411795846418314909171504618740018384173764288227484020560825499827367846972592261640024341859766836988546620746588652851508252214929221657526529 (-2263136358847561677/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0021_11 : ReplayLeaf 83 9 := (decodeReplayLeaf 16 3930080562512171481585439184582273817809043236498327604440573156252086696211995343971791509235338726824738849591192243922808019887778713167232660480420663306719125029821506660021929969816737952283247246514770496980504698563020195184965998643978368 (-1131634455346802657/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0021 : ChartTree 83 9 :=
  .split 2 false
    (.leaf leaf_relativeHlawka330Band3Box0021_0)
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0021_1)
              (.leaf leaf_relativeHlawka330Band3Box0021_2))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0021_3)
              (.leaf leaf_relativeHlawka330Band3Box0021_4)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0021_5)
            (.leaf leaf_relativeHlawka330Band3Box0021_6)))
        (.leaf leaf_relativeHlawka330Band3Box0021_7))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0021_8)
            (.leaf leaf_relativeHlawka330Band3Box0021_9))
          (.leaf leaf_relativeHlawka330Band3Box0021_10))
        (.leaf leaf_relativeHlawka330Band3Box0021_11)))

private def supportIndex_relativeHlawka330Band3Box0021 {n : ℕ} (start : ℕ) (h : start+n≤83)
    (j : Fin n) : Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0021_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0021.support (supportIndex_relativeHlawka330Band3Box0021 0 (by decide) j)).witness).Valid supportGridRelative553d160n64 (553/393:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0021_through83 : ∀ j : Fin 19, ((model_relativeHlawka330Band3Box0021.support (supportIndex_relativeHlawka330Band3Box0021 64 (by decide) j)).witness).Valid supportGridRelative553d160n64 (553/393:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0021 : ∀ j, ((model_relativeHlawka330Band3Box0021.support j).witness).Valid supportGridRelative553d160n64 (553/393:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0021 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0021_through64 a
    rwa [hEq] at hValid
  by_cases ht83 : j.val<83
  · let a : Fin 19 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0021 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0021_through83 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0021_0_valid : leaf_relativeHlawka330Band3Box0021_0.Valid model_relativeHlawka330Band3Box0021 ((tailRatioRanges (1/4:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0021) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 false false) leaf_relativeHlawka330Band3Box0021_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0021_1_valid : leaf_relativeHlawka330Band3Box0021_1.Valid model_relativeHlawka330Band3Box0021 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0021) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0021_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0021_2_valid : leaf_relativeHlawka330Band3Box0021_2.Valid model_relativeHlawka330Band3Box0021 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0021) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0021_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0021_3_valid : leaf_relativeHlawka330Band3Box0021_3.Valid model_relativeHlawka330Band3Box0021 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0021) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0021_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0021_4_valid : leaf_relativeHlawka330Band3Box0021_4.Valid model_relativeHlawka330Band3Box0021 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0021) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0021_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0021_5_valid : leaf_relativeHlawka330Band3Box0021_5.Valid model_relativeHlawka330Band3Box0021 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0021) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0021_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0021_6_valid : leaf_relativeHlawka330Band3Box0021_6.Valid model_relativeHlawka330Band3Box0021 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0021) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0021_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0021_7_valid : leaf_relativeHlawka330Band3Box0021_7.Valid model_relativeHlawka330Band3Box0021 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0021) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0021_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0021_8_valid : leaf_relativeHlawka330Band3Box0021_8.Valid model_relativeHlawka330Band3Box0021 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0021) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0021_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0021_9_valid : leaf_relativeHlawka330Band3Box0021_9.Valid model_relativeHlawka330Band3Box0021 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0021) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0021_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0021_10_valid : leaf_relativeHlawka330Band3Box0021_10.Valid model_relativeHlawka330Band3Box0021 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0021) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0021_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0021_11_valid : leaf_relativeHlawka330Band3Box0021_11.Valid model_relativeHlawka330Band3Box0021 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0021) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band3Box0021_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0021 : tree_relativeHlawka330Band3Box0021.Valid model_relativeHlawka330Band3Box0021 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band3Box0021_0_valid,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0021_1_valid,leaf_relativeHlawka330Band3Box0021_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0021_3_valid,leaf_relativeHlawka330Band3Box0021_4_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0021_5_valid,leaf_relativeHlawka330Band3Box0021_6_valid⟩⟩,leaf_relativeHlawka330Band3Box0021_7_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0021_8_valid,leaf_relativeHlawka330Band3Box0021_9_valid⟩,leaf_relativeHlawka330Band3Box0021_10_valid⟩,leaf_relativeHlawka330Band3Box0021_11_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0021 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(553/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0021.orders model_relativeHlawka330Band3Box0021.signs := by
    simpa only [model_relativeHlawka330Band3Box0021,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0021.orders model_relativeHlawka330Band3Box0021.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0021.orders model_relativeHlawka330Band3Box0021.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0021.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0020_7_valid
    · exact cap_relativeHlawka330Band3Box0020_0_valid
    · exact cap_relativeHlawka330Band3Box0020_1_valid
    · exact cap_relativeHlawka330Band3Box0020_3_valid
    · exact cap_relativeHlawka330Band3Box0020_2_valid
    · exact cap_relativeHlawka330Band3Box0020_5_valid
    · exact cap_relativeHlawka330Band3Box0020_4_valid
    · exact cap_relativeHlawka330Band3Box0020_6_valid
    · exact cap_relativeHlawka330Band3Box0021_8_valid
  have hExtra : model_relativeHlawka330Band3Box0021.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0021.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0021,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0021.signs i (model_relativeHlawka330Band3Box0021.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0021 p (69/20 : ℝ) (553/160:ℚ) (553/393:ℚ) supportGridRelative553d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative553d160n64,support_relativeHlawka330Band3Box0021,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0021 valid_relativeHlawka330Band3Box0021
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(553/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0020 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0021 p ha hb X h he ht

#print axioms solution
