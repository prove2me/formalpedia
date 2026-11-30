-- Prove2me | solution 1 for Hlawka330.b0r20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:56:16.176148+00:00
-- url     : https://prove2.me/submissions/cc1be267-fc95-4e23-b891-bd360512c681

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

def gridExponentsRelative1059d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112143588802, 10112143588805), (10224664248317, 10224664248320), (10337560331213, 10337560331216),
  (10450830209894, 10450830209897), (10564472276122, 10564472276125), (10678484940634, 10678484940637), (10792866632786, 10792866632789),
  (10907615800193, 10907615800196), (11022730908384, 11022730908387), (11138210440471, 11138210440474), (11254052896815, 11254052896818),
  (11370256794710, 11370256794713), (11486820668073, 11486820668076), (11603743067137, 11603743067140), (11721022558161, 11721022558164),
  (11838657723137, 11838657723140), (11956647159512, 11956647159515), (12074989479913, 12074989479916), (12193683311881, 12193683311884),
  (12312727297607, 12312727297610), (12432120093680, 12432120093683), (12551860370838, 12551860370841), (12671946813728, 12671946813731),
  (12792378120663, 12792378120666), (12913153003398, 12913153003401), (13034270186898, 13034270186901), (13155728409122, 13155728409125),
  (13277526420806, 13277526420809), (13399662985251, 13399662985254), (13522136878120, 13522136878123), (13644946887235, 13644946887238),
  (13768091812379, 13768091812382), (13891570465108, 13891570465111), (14015381668560, 14015381668563), (14139524257272, 14139524257275),
  (14263997077000, 14263997077003), (14388798984543, 14388798984546), (14513928847571, 14513928847574), (14639385544459, 14639385544462),
  (14765167964118, 14765167964121), (14891275005836, 14891275005839), (15017705579123, 15017705579126), (15144458603550, 15144458603553),
  (15271533008603, 15271533008606), (15398927733534, 15398927733537), (15526641727214, 15526641727217), (15654673947992, 15654673947995),
  (15783023363557, 15783023363560), (15911688950800, 15911688950803), (16040669695679, 16040669695682), (16169964593094, 16169964593097),
  (16299572646750, 16299572646753), (16429492869038, 16429492869041), (16559724280910, 16559724280913), (16690265911756, 16690265911759),
  (16821116799289, 16821116799292), (16952275989426, 16952275989429), (17083742536173, 17083742536176), (17215515501517, 17215515501520),
  (17347593955315, 17347593955318), (17479976975184, 17479976975187), (17612663646398, 17612663646401), (17745653061785, 17745653061788),
  (17878944321622, 17878944321625), (18012536533538, 18012536533541), (18146428812416, 18146428812419), (18280620280297, 18280620280300),
  (18415110066283, 18415110066286), (18549897306448, 18549897306451), (18684981143745, 18684981143748), (18820360727918, 18820360727921),
  (18956035215412, 18956035215415), (19092003769290, 19092003769293), (19228265559146, 19228265559149), (19364819761023, 19364819761026),
  (19501665557331, 19501665557334), (19638802136767, 19638802136770), (19776228694235, 19776228694238), (19913944430772, 19913944430775),
  (20051948553467, 20051948553470), (20190240275391, 20190240275394), (20328818815520, 20328818815523), (20467683398663, 20467683398666),
  (20606833255393, 20606833255396), (20746267621977, 20746267621980), (20885985740305, 20885985740308), (21025986857825, 21025986857828),
  (21166270227472, 21166270227475), (21306835107612, 21306835107615), (21447680761966, 21447680761969), (21588806459557, 21588806459560),
  (21730211474640, 21730211474643), (21871895086648, 21871895086651), (22013856580125, 22013856580128), (22156095244672, 22156095244675),
  (22298610374885, 22298610374888), (22441401270302, 22441401270305), (22584467235341, 22584467235344), (22727807579251, 22727807579254),
  (22871421616050, 22871421616053), (23015308664478, 23015308664481), (23159468047940, 23159468047943), (23303899094455, 23303899094458),
  (23448601136605, 23448601136608), (23593573511483, 23593573511486), (23738815560648, 23738815560651), (23884326630067, 23884326630070),
  (24030106070077, 24030106070080), (24176153235329, 24176153235332), (24322467484747, 24322467484750), (24469048181479, 24469048181482),
  (24615894692853, 24615894692856), (24763006390330, 24763006390333), (24910382649462, 24910382649465), (25058022849850, 25058022849853),
  (25205926375096, 25205926375099), (25354092612767, 25354092612770), (25502520954349, 25502520954352), (25651210795207, 25651210795210),
  (25800161534547, 25800161534550), (25949372575374, 25949372575377), (26098843324451, 26098843324454), (26248573192266, 26248573192269),
  (26398561592988, 26398561592991), (26548807944434, 26548807944437), (26699311668028, 26699311668031), (26850072188767, 26850072188770),
  (27001088935186, 27001088935189)
]

def supportGridRelative1059d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1059d320n128[i.val]!⟩

theorem supportGridValidRelative1059d320n128 : supportGridRelative1059d320n128.Valid (1059/739:ℚ) (1059/739:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (529/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (583108287357/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (402261761287/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3083108287357/2500000000000 : ℝ) ^ (529/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3083108287357/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(529/160:ℚ)) ⟨3083108287357, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (871342512161/625000000000 : ℝ) ^ (529/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(871342512161/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(529/160:ℚ)) ⟨871342512161, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (529/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(699073747/581900000:ℚ),(2583790557/1163800000:ℚ),(22401/31250:ℚ),(583108287357/2500000000000:ℚ),(402261761287/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0200_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(124947/50000000:ℚ),(50541/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0200_0_valid : cap_relativeHlawka330Band0Box0200_0.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0200_0) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(522213761/5000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(522213761/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0200_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(124947/50000000:ℚ),(124947/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0200_1_valid : cap_relativeHlawka330Band0Box0200_1.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0200_1) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0200_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9997508086529/10000000000000:ℚ),(62469/25000000:ℚ),(14039/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0200_2_valid : cap_relativeHlawka330Band0Box0200_2.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0200_2) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(522213761/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(522213761/5000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0200_3 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(50541/100000000:ℚ),(124947/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0200_3_valid : cap_relativeHlawka330Band0Box0200_3.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0200_3) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(522213761/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(522213761/5000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0200_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997508086529/10000000000000:ℚ),(14039/3125000:ℚ),(62469/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0200_4_valid : cap_relativeHlawka330Band0Box0200_4.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0200_4) (p:=(529/160:ℚ)) (caps:=![⟨(522213761/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(522213761/5000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0200_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4987723290283/5000000000000:ℚ),(276771/12500000:ℚ),(49943/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0200_5_valid : cap_relativeHlawka330Band0Box0200_5.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0200_5) (p:=(529/160:ℚ)) (caps:=![⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0200_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(1232031/100000000:ℚ),(124947/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0200_6_valid : cap_relativeHlawka330Band0Box0200_6.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0200_6) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0200_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987723290283/5000000000000:ℚ),(49943/20000000:ℚ),(276771/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0200_7_valid : cap_relativeHlawka330Band0Box0200_7.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0200_7) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0200_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002783/5000000000000:ℚ),(124947/50000000:ℚ),(1232031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0200_8_valid : cap_relativeHlawka330Band0Box0200_8.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0200_8) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0200_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987723295289/5000000000000:ℚ),(307787/25000000:ℚ),(276771/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0200_9_valid : cap_relativeHlawka330Band0Box0200_9.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0200_9) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0200_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000077/10000000000000:ℚ),(1232031/100000000:ℚ),(1232031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0200_10_valid : cap_relativeHlawka330Band0Box0200_10.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0200_10) (p:=(529/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0200_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987723295289/5000000000000:ℚ),(276771/12500000:ℚ),(307787/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0200_11_valid : cap_relativeHlawka330Band0Box0200_11.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0200_11) (p:=(529/160:ℚ)) (caps:=![⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(102197236831/10000000000000:ℚ),(102197236831/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0200 : ChartReplay 128 70 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1059d320n128 (by decide) (1059/739:ℚ) 888247993728983708165279673151109065030553297449829145846997787283914480093878366534145452956429152389131355409382169207597987958650022035752097185783956487364511118587271382473630151071074375556253986130850622465765021438672107975415955467101554687001321056176978758196333332378133016530253284418249241564774565570839829200943233826213255138646890770427828942460986317115117205548463559638883803886998584020473424547226247236453888471931682359833276881104442943715946663790499994589008500364613871602692474839125147911311900516520307294500925951577741390809430898341822501615688905719624675734061557773239656301379369832971494279806442370475495656920779076441061425935828052347770857571514809184833724625237881078974399846635141510085296262370828649585069638574629896743550791390587481132804914056451117212679317709449067354985327175664685036200806934140960639425585625516993242098047015969455735679812520117893079140862098559629806380918169908223190484899307822885411017050006498070095307289784303095606282516672515625568820155191772734096596917796609888418527982222400833055191417709096998013604134747031381431907690428122932174088915843760186408427858231985038870837538028880522988321306643164989379445596399852485842361597443971211446324418037140705282251493665956002120875626455143677607935843294551615991759226958367037633316503825229312693818698857185434432993555382286547273375308499074849552440588780718506216373056062701600957558255667248546966560672353623490669746320357542141654271818888395642301426914779608803058849267807672711440742286868361084392597941076906922018726284972697817509799843229454337763344255941858825611426905113035535404373422295796480752057554737127688312057061712980089340772317072678310198636623383202949057233039193727419061065291557588301820787192165574842112451161873576721 j.val
  caps := ![cap_relativeHlawka330Band0Box0200_0,cap_relativeHlawka330Band0Box0200_1,cap_relativeHlawka330Band0Box0200_2,cap_relativeHlawka330Band0Box0200_3,cap_relativeHlawka330Band0Box0200_4,cap_relativeHlawka330Band0Box0200_5,cap_relativeHlawka330Band0Box0200_6,cap_relativeHlawka330Band0Box0200_7,cap_relativeHlawka330Band0Box0200_8,cap_relativeHlawka330Band0Box0200_9,cap_relativeHlawka330Band0Box0200_10,cap_relativeHlawka330Band0Box0200_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0200_0 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3653628148366846417460051186669944899436422526678678777701131019151552398403403683085520653734211348573449645588269595611228588800049417732371906514682631792316962370622187530485397091645679759359925159763045059820182308849172294443034607808712835 (-3060887837578391677652307/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0200_1 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3653486661435598023696621630159695820389769696254307870927393194961819020192100501229154337752731464196648210658606199868682468135580560717326499838762423128793008599599894573573025363120569053670836527141725675835172781151687581678297572919042306 (-6121538625431493553519473/1454750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0200_2 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3653623329684541064526235252185781432013682070839519067330277070467298428423497675748483767014687744914203733725402987075871997815235164992304316633035757945274915692367776942002410958189257400920788420415815974752764069882732676242614171716116738 (-3060883781203183973739807/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0200_3 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3650239546782237050296718348786525377076347736065380842782856056818867376487984439579179140502244374526531477523207364101370163692035642056505616875081733349059453269130040843100168906530583319097564976486985648831328243534017411332226006758809857 (-3058048962262336569943587/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0200_4 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3653359552410471240027057831489866405631471215638608919687506215046330855341720098490796791810682449002084754162420060310412908562611214586975574572476476434255173551231393555006498835050337519378829634578215783234115851973925557166953311876505857 (-1530331396284283734714807/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0200_5 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3651981669740552171603937881133016058829067209400572194711543459508302925916352578287886034506548504768446129014317537915018159474921445957496443819814835822379844900212501005220159801166465397894646500015708233808796439799427889425088265109983362 (-48952135321180559883/11638000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0200_6 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3652478202393419477965433350786567849598554878935054240308600959804562019466323917897041572808693682418805275732850712928260492190476640564523018693838622329156835842751116521008011873936596940961952069026949669170064017247039398570182719876981000 (-1529962216603487895958557/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0200_7 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3653197384215709102126978386051895628906540284831045543665170803719194403785178710337059593648379103417019302745245437376360232514128133011137252097457065807247484435064302548742132337440788160424754414340699333671640217293302955322325220572619016 (-6121053937166153268054729/1454750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0200_8 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3652677435371532813237081316067752626107820925409697291335486934830583269830011961112306991306102225207835664496139234177509607992501987663667329985609848389203676729111408382670473232154131347404682026162789411382623238040638146540475387925487744 (-612018268431168427989159/145475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0200_9 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3648457363643461089036537144515520396645791641178333964319703704338179145751111445796793292728484903653363723123668275928868735586523747146810545759241933054144661483356958593804063777740171253535329077171631644919854955742383738227349345654063232 (-3056555880765700739321319/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0200_10 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3652000371437281937774268022628526257976186225612940369459988180414352955507628923237898108043732575123516094581865042359534504653875418814683012228775088315731958248993711221597775187496881399318829381732248233588517724860569615789405909636427904 (-764881025770775381345247/181843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0200_11 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3651722528820267966295231628072672229322007037897096421296979661175010375917076469168086689314944119201005756106477557390131840111155718487630105170173977563670366001044621350565899604343680822359673273898769227845383315073160684152355444567441536 (-1529645689720627828519437/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0200_12 : ReplayLeaf 70 12 := (decodeReplayLeaf 16 3651174944181898968110695205029883364655832350467507476303543836616051448659148768278901177201197875634485194865224046173123050508076856431481308193584148564863212406375599528864894924653408145233898745860224108386303952480424640078556829273964672 (-3058832599172786803503681/727375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0200 : ChartTree 70 12 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 0 true
                (.leaf leaf_relativeHlawka330Band0Box0200_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0200_1)
                  (.leaf leaf_relativeHlawka330Band0Box0200_2)))
              (.leaf leaf_relativeHlawka330Band0Box0200_3))
            (.leaf leaf_relativeHlawka330Band0Box0200_4))
          (.leaf leaf_relativeHlawka330Band0Box0200_5))
        (.leaf leaf_relativeHlawka330Band0Box0200_6))
      (.leaf leaf_relativeHlawka330Band0Box0200_7))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0200_8)
            (.leaf leaf_relativeHlawka330Band0Box0200_9))
          (.leaf leaf_relativeHlawka330Band0Box0200_10))
        (.leaf leaf_relativeHlawka330Band0Box0200_11))
      (.leaf leaf_relativeHlawka330Band0Box0200_12))

private def supportIndex_relativeHlawka330Band0Box0200 {n : ℕ} (start : ℕ) (h : start+n≤70)
    (j : Fin n) : Fin 70 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0200_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0200.support (supportIndex_relativeHlawka330Band0Box0200 0 (by decide) j)).witness).Valid supportGridRelative1059d320n128 (1059/739:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0200_through70 : ∀ j : Fin 6, ((model_relativeHlawka330Band0Box0200.support (supportIndex_relativeHlawka330Band0Box0200 64 (by decide) j)).witness).Valid supportGridRelative1059d320n128 (1059/739:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0200 : ∀ j, ((model_relativeHlawka330Band0Box0200.support j).witness).Valid supportGridRelative1059d320n128 (1059/739:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0200 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0200_through64 a
    rwa [hEq] at hValid
  by_cases ht70 : j.val<70
  · let a : Fin 6 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0200 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0200_through70 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0200_0_valid : leaf_relativeHlawka330Band0Box0200_0.Valid model_relativeHlawka330Band0Box0200 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0200_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0200_1_valid : leaf_relativeHlawka330Band0Box0200_1.Valid model_relativeHlawka330Band0Box0200 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0200_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0200_2_valid : leaf_relativeHlawka330Band0Box0200_2.Valid model_relativeHlawka330Band0Box0200 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0200_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0200_3_valid : leaf_relativeHlawka330Band0Box0200_3.Valid model_relativeHlawka330Band0Box0200 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0200_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0200_4_valid : leaf_relativeHlawka330Band0Box0200_4.Valid model_relativeHlawka330Band0Box0200 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0200_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0200_5_valid : leaf_relativeHlawka330Band0Box0200_5.Valid model_relativeHlawka330Band0Box0200 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0200_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0200_6_valid : leaf_relativeHlawka330Band0Box0200_6.Valid model_relativeHlawka330Band0Box0200 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0200_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0200_7_valid : leaf_relativeHlawka330Band0Box0200_7.Valid model_relativeHlawka330Band0Box0200 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0200_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0200_8_valid : leaf_relativeHlawka330Band0Box0200_8.Valid model_relativeHlawka330Band0Box0200 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0200_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0200_9_valid : leaf_relativeHlawka330Band0Box0200_9.Valid model_relativeHlawka330Band0Box0200 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0200_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0200_10_valid : leaf_relativeHlawka330Band0Box0200_10.Valid model_relativeHlawka330Band0Box0200 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0200_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0200_11_valid : leaf_relativeHlawka330Band0Box0200_11.Valid model_relativeHlawka330Band0Box0200 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0200_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0200_12_valid : leaf_relativeHlawka330Band0Box0200_12.Valid model_relativeHlawka330Band0Box0200 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0200) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0200_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0200 : tree_relativeHlawka330Band0Box0200.Valid model_relativeHlawka330Band0Box0200 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0200_0_valid,⟨leaf_relativeHlawka330Band0Box0200_1_valid,leaf_relativeHlawka330Band0Box0200_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0200_3_valid⟩,leaf_relativeHlawka330Band0Box0200_4_valid⟩,leaf_relativeHlawka330Band0Box0200_5_valid⟩,leaf_relativeHlawka330Band0Box0200_6_valid⟩,leaf_relativeHlawka330Band0Box0200_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0200_8_valid,leaf_relativeHlawka330Band0Box0200_9_valid⟩,leaf_relativeHlawka330Band0Box0200_10_valid⟩,leaf_relativeHlawka330Band0Box0200_11_valid⟩,leaf_relativeHlawka330Band0Box0200_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0200 (p : ℝ) (hpa : (529/160 : ℝ)≤p) (hpb : p≤(1059/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (699073747/581900000 : ℝ) (2583790557/1163800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0200.orders model_relativeHlawka330Band0Box0200.signs := by
    simpa only [model_relativeHlawka330Band0Box0200,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0200.orders model_relativeHlawka330Band0Box0200.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0200.orders model_relativeHlawka330Band0Box0200.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0200.caps j).Valid (529/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0200_0_valid
    · exact cap_relativeHlawka330Band0Box0200_1_valid
    · exact cap_relativeHlawka330Band0Box0200_2_valid
    · exact cap_relativeHlawka330Band0Box0200_3_valid
    · exact cap_relativeHlawka330Band0Box0200_4_valid
    · exact cap_relativeHlawka330Band0Box0200_5_valid
    · exact cap_relativeHlawka330Band0Box0200_6_valid
    · exact cap_relativeHlawka330Band0Box0200_7_valid
    · exact cap_relativeHlawka330Band0Box0200_8_valid
    · exact cap_relativeHlawka330Band0Box0200_9_valid
    · exact cap_relativeHlawka330Band0Box0200_10_valid
    · exact cap_relativeHlawka330Band0Box0200_11_valid
  have hExtra : model_relativeHlawka330Band0Box0200.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0200.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0200,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0200.signs i (model_relativeHlawka330Band0Box0200.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0200 p (529/160 : ℝ) (1059/320:ℚ) (1059/739:ℚ) supportGridRelative1059d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1059d320n128,support_relativeHlawka330Band0Box0200,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0200 valid_relativeHlawka330Band0Box0200
private def cap_relativeHlawka330Band0Box0201_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997508083397/10000000000000:ℚ),(14039/3125000:ℚ),(25269/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0201_3_valid : cap_relativeHlawka330Band0Box0201_3.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0201_3) (p:=(529/160:ℚ)) (caps:=![⟨(522213761/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(522213761/5000000000000:ℚ),(522213761/5000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(522213761/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0201_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498754139071/2500000000000:ℚ),(89843/20000000:ℚ),(89843/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0201_4_valid : cap_relativeHlawka330Band0Box0201_4.Valid (529/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0201_4) (p:=(529/160:ℚ)) (caps:=![⟨(522213761/5000000000000:ℚ),(522213761/5000000000000:ℚ)⟩,⟨(522213761/5000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(522213761/5000000000000:ℚ)⟩,⟨(10331389393/10000000000000:ℚ),(10331389393/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0201 : ChartReplay 128 166 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1059d320n128 (by decide) (1059/739:ℚ) 8852127176824300760368996580757331133697449639168198252276553494833785427687778363914966169940519790183958772918411631246082991162340895915149721390444896433209535653439175701341489166049129931482038306557036551841677241152375284770953130632477788993145289169861551189862677322075233737725597760825004577967494288154003281966388934047368384299674352374300838275230377285350275590366727778053081821990201417142617171474422005453636370977744938625854458355197859132330447195862062339277017848834900789277810229141122206593267401939772022794412608064510284127217805925728332684119898350858174467380350714688642389575205869654010028386224551255679849204009470788811958483467878192323128430364280183491269452322888334892933769575454910938349521123055976895476614636007574133756772464482247396350131524101057816145851092820270341927798812408389950088909897706913896078514541214609819179362228588070132212429404368432289631297783384087793306855054752380336998062786844733245864800258912092990655764280969962163034130403313191244520246834806586674707435889085385679156591039104264341539638684944510188517449659193311685762955964214402505943980202350374445446976658766378047415906838468837099496509331890371763239625766931578558226493814688440041854639193506629258740152516808199881591434095716330691387755601902381764177790404029520496159301778452533092401002356974520143626600391046545960096657635329720284274854847336845887371414393835212865645435210767730060350943589466551505691155197749079480275123834634407245920706187573515997491465276171803594837994655938091264800473656116346006737135901198201606242260434047410140928347948847545635131638159190778299640428865285482120281906341074583522522188795514099496650940502097636766946294223593140185979425770454968679202108829188734510209116357750119508769453907322969351481266076075764527214966577171864980873713209519264973235254595823286040548383579264475697274656230630013233856287790569733963819053572817778383773136103333112926235276241457991445593992846679168033589293365649710704488427824469866537072296449093888000964971120994770244477203832020494196139885678379398069167484098077016937638633985490470242466102394571973043335591352344679560398235791798833345768683068166748466952366434522616606702319482321768931922993111242922291509480261323410228860050700067971195158007578941389720113053822846160724530079795886312863464598006380104292899470707526068475118412922256322615502410328672031259528057678237490946009870496607452935866230582372290783903245918764581039520872325794902812209785586431506555841463768727362667300629897620506615002510911481510069850794592480943608525105920612013094040582388114251516044156652747626568916818354085153782530143090250903327058620069923018682488882003538128547825815532461875388410086920352237942644797217137666480359499058224201535565981851615621176736603928746966789026772700432098592184974503216763882542937335033716688564151673091386696200235050782600952454698965698547292326580892647406689104649689161998276948129310020590317572869880399586258226140241237619122364990656093854425713275986888530431429540207535322939660455288409278778174305655865850802160186514113115715152462705222855478173873026421317670775067885874257272478850393804413293879807527838141959672014572739857622842842881774833207169237598524699672244393042451550610919029836939292026704538706359796116793449992988280770894398709946794496412269352828246067307328766849133732100190237261258313864853340607396849937530060469515542597330406251116824490351709801288232145900232731028256054815573694894633188320228648107046748948357133416989290971772996510237157019206307840596463009852728276397982082085808268434377670880891674072791306649348573660683983829611300587014417894615751781147364485987398477859842554924590966782701314946322655496208854302838720410561796819552584480305141941242565844858110590177236666449977193785730508935380826468211059005824353443505388608307221237586408205055905932930211134048117171539412833808718739001914788670331909013202249492603168751840326579769863464634481414509844397973183321526826220996610104879323827236536039064812457915105551400205253245703236505731180492627865778991550594156821123941188989633442381643930177049010715461049937843551077682081920130201232414290764536153249000188533206460771032098 j.val
  caps := ![cap_relativeHlawka330Band0Box0200_1,cap_relativeHlawka330Band0Box0200_3,cap_relativeHlawka330Band0Box0200_4,cap_relativeHlawka330Band0Box0201_3,cap_relativeHlawka330Band0Box0201_4,cap_relativeHlawka330Band0Box0200_5,cap_relativeHlawka330Band0Box0200_6,cap_relativeHlawka330Band0Box0200_9,cap_relativeHlawka330Band0Box0200_10]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0201_0 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653562015208076059092892467780137540686545887594173071363432047306608404701239703610379485056325458008763404800344616521141782221934557187970624001915627719470043320445567067814275307779239140744154482690323804273953204300712687135339493528002816 (-3060832404721853188277307/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_1 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653514505605241521926436729813986541532358327249227788088652927175542857651716744730736746137142894403376858762649527221275165976597433999980288693615759433058592668919963537297222369769331081781857016177865402634166911066938785916324477833928960 (-6121585300605981886480527/1454750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_2 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653507707356151850941473497120120556757790749715823988375348188896143559352032549070550591499081785820282246691620528359735598924710783137313548616503744233311686210399804329451682911637012636001982470317373241249077347473721123768814874430050433 (-765196745643365458149987/181843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_3 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653673183511199297759253395869354702253516685679180848673663800097048648659235402465130213104442796830893964557227339648991991031501806488748250992347657604544431014492186779622398950286419594823086074836173974750589229245463320841594836274086019 (-6121851203067952102935141/1454750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_4 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653625752049159410449530188565045766288221235995866020457628937631868410359413721482033545615535635070261454904558250077157751534783953817670110282967503831331324402984847766375013688364110736465184290960907239618935855438384940338792354406031620 (-6121771642054658304266949/1454750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_5 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653639713204377872079319499807280973725956058509833430362870980528060601841352669074627164793435692348059954463259385439220790516637325593159722781855016083146600303579245588403613557138387974743921573282310140119486286739109799948274202336649476 (-6121795013347064283417087/1454750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_6 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653644219323506317087695187892414504164923639259246269631784646315391881372136880890524602530597837311444062695514188270032431669056071627890894655695523815463236035749991542590767954803026278401922821767188948417296893936314946402213658561962244 (-1224360543382212985894803/290950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_7 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653644610027476988350102536347273119872420387958079585455050157263433097701474552700457388252757129161820820239107824827839170237677109702955220206191672640895220034479502004030689780020049624217635478237924504893677398076884691080964906358235396 (-1530450785808474780668223/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_8 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3651976173838031469665157516968472351561392188707439273971389439572354288604515198136314028081364154912661196155572341438765306188364834604460972791762839545381737063243658733612390062253168249838638477844624591680257329899199679303244983720304896 (-3059503817084055701406921/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_9 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3652988435732191598265368738659613155577497289105931763897411550307025322344651583135157143036442092822427059554946301325482774133835794018716892572114057685701898088691620509524761950675758585012226933459935505917645976398916219929219923003154561 (-3060351882571229333927307/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_10 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653551023403034819318705339622134264786703658977139469214028443673250970582019756889174900598959281436911071330827899288389690910104211690113836685573625245568396848635826432616091821614496247466198188626571543479466411904068922979116629541871874 (-3060823214862905839160193/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_11 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3652667902194648375823144577680411685014416024383756070420845132652016289689633612907359237438171718954720638860659072739667702554432470531371898305715194477019637184671120278749774982711235968453002597085293890344496414963375117909324351857844480 (-1530041724805741662302307/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_12 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653675866345131455934428593147608234436552596444574902070039143533051677666608832373781449389462546808588752413633502597335835524919127785627344788765086644922077314274215559185060097315484693014945622193309532871309811548089702935099310303174912 (-3060927779053981847697693/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_13 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653487755406715931293703655180414933759810291108863013960138206575999659586356044486824558575931134900457030266779159478125249999438611403694988032198038072762584599066622814792509371917400137217951833896459151298821322243638664734567606770295040 (-1530385111466828572539807/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_14 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3652696605913027205308239422935142969554528504618209505975758048199308613534945474047279063824645233391836406011140303935006604806863180739143568643061992161994000899643716538264938031175105632599587934148471693940166347552934683238129387166027904 (-3060107403127161196169421/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_15 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3652149906870325617192253966583835177551619279579130835220407417433179876752457139367899864965472859437019677060933047309932002058144399703130624493719046319643876720616584839555855417730649257124908997242367969774639329246333282921021416839602304 (-1529824686171064935733557/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_16 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653634972662867035644134238155735925849893346509655596562826138354913349013210730483294415055821413380800306073240056475930828325670673350414489572492323864851790218974682902181296119637742464923517606305246095104710754415460895386953432028110976 (-3060893524221554050764807/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_17 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653465094576417236435809781166638122227618010355118433627724152551979551278838406887254352476193370218183528139956239813422432061404877874080919800712484178213631858137074616236328416081930110279697032081913839591024941229220677885351468525142146 (-244860097628514576171/58190000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_18 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653074208277220492846090627186052101121543676454469299657786738446513325581364079711420612947352958987697558037722592151129184863841122599787827643894299484316222359579458581783797038804420926402398700313296924659640222080655549428908832617308290 (-3060423747238979837583819/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_19 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653175843403459427437825608175512278338671047144992261118837386179514534134195191192786347407230222146296426678475672075719806764868641000951115640029157635386107176016149230047812399672556718104869251776064831356390643500274476895919253176017160 (-1224203564029695421986999/290950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_20 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3653546855894013651238886849100931766279507355675293347242028701542361538631798345111621608771522330319049165563593830396596294484070360114525549513977000016200288441139505583551256163313173265683577259430817941016651001166334235684801591829684486 (-3060819729700634656764807/727375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_21 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3644529304063073711617920008312104328408052141953760365785507208855053558085912463420741015394932204820189933014518227822674260204551049397452898719623143428909652662517973416772504856337346339897574727526268779901911440743742437029497052794282246 (-1526632582803183123221319/363687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0201_22 : ReplayLeaf 166 9 := (decodeReplayLeaf 16 3650221522305722663819233797595904538852306982074053545393935401832294642353785936004324273300766901340995109362071502106648229547887030775388121110682375876907972507529664539986963694252495529756688401832617301144967020437680493405805849571717250 (-6116067696701686598967357/1454750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0201 : ChartTree 166 9 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0201_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0201_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band0Box0201_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band0Box0201_3)
                      (.split 1 true
                        (.split 2 true
                          (.leaf leaf_relativeHlawka330Band0Box0201_4)
                          (.leaf leaf_relativeHlawka330Band0Box0201_5))
                        (.split 2 true
                          (.leaf leaf_relativeHlawka330Band0Box0201_6)
                          (.leaf leaf_relativeHlawka330Band0Box0201_7)))))))
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band0Box0201_8)
                (.split 0 false
                  (.leaf leaf_relativeHlawka330Band0Box0201_9)
                  (.leaf leaf_relativeHlawka330Band0Box0201_10))))
            (.split 2 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0201_11)
                (.leaf leaf_relativeHlawka330Band0Box0201_12))
              (.leaf leaf_relativeHlawka330Band0Box0201_13)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0201_14)
              (.leaf leaf_relativeHlawka330Band0Box0201_15))
            (.leaf leaf_relativeHlawka330Band0Box0201_16)))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0201_17)
          (.leaf leaf_relativeHlawka330Band0Box0201_18)))
      (.leaf leaf_relativeHlawka330Band0Box0201_19))
    (.split 0 true
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band0Box0201_20)
        (.leaf leaf_relativeHlawka330Band0Box0201_21))
      (.leaf leaf_relativeHlawka330Band0Box0201_22))

private def supportIndex_relativeHlawka330Band0Box0201 {n : ℕ} (start : ℕ) (h : start+n≤166)
    (j : Fin n) : Fin 166 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0201_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0201.support (supportIndex_relativeHlawka330Band0Box0201 0 (by decide) j)).witness).Valid supportGridRelative1059d320n128 (1059/739:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0201_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0201.support (supportIndex_relativeHlawka330Band0Box0201 64 (by decide) j)).witness).Valid supportGridRelative1059d320n128 (1059/739:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0201_through166 : ∀ j : Fin 38, ((model_relativeHlawka330Band0Box0201.support (supportIndex_relativeHlawka330Band0Box0201 128 (by decide) j)).witness).Valid supportGridRelative1059d320n128 (1059/739:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0201 : ∀ j, ((model_relativeHlawka330Band0Box0201.support j).witness).Valid supportGridRelative1059d320n128 (1059/739:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0201 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0201_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0201 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0201_through128 a
    rwa [hEq] at hValid
  by_cases ht166 : j.val<166
  · let a : Fin 38 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0201 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0201_through166 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0201_0_valid : leaf_relativeHlawka330Band0Box0201_0.Valid model_relativeHlawka330Band0Box0201 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0201_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_1_valid : leaf_relativeHlawka330Band0Box0201_1.Valid model_relativeHlawka330Band0Box0201 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0201_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_2_valid : leaf_relativeHlawka330Band0Box0201_2.Valid model_relativeHlawka330Band0Box0201 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0201_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_3_valid : leaf_relativeHlawka330Band0Box0201_3.Valid model_relativeHlawka330Band0Box0201 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0201_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_4_valid : leaf_relativeHlawka330Band0Box0201_4.Valid model_relativeHlawka330Band0Box0201 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0201_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_5_valid : leaf_relativeHlawka330Band0Box0201_5.Valid model_relativeHlawka330Band0Box0201 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0201_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_6_valid : leaf_relativeHlawka330Band0Box0201_6.Valid model_relativeHlawka330Band0Box0201 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band0Box0201_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_7_valid : leaf_relativeHlawka330Band0Box0201_7.Valid model_relativeHlawka330Band0Box0201 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0201_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_8_valid : leaf_relativeHlawka330Band0Box0201_8.Valid model_relativeHlawka330Band0Box0201 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0201_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_9_valid : leaf_relativeHlawka330Band0Box0201_9.Valid model_relativeHlawka330Band0Box0201 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0201_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_10_valid : leaf_relativeHlawka330Band0Box0201_10.Valid model_relativeHlawka330Band0Box0201 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0201_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_11_valid : leaf_relativeHlawka330Band0Box0201_11.Valid model_relativeHlawka330Band0Box0201 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0201_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_12_valid : leaf_relativeHlawka330Band0Box0201_12.Valid model_relativeHlawka330Band0Box0201 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0201_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_13_valid : leaf_relativeHlawka330Band0Box0201_13.Valid model_relativeHlawka330Band0Box0201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0201_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_14_valid : leaf_relativeHlawka330Band0Box0201_14.Valid model_relativeHlawka330Band0Box0201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0201_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_15_valid : leaf_relativeHlawka330Band0Box0201_15.Valid model_relativeHlawka330Band0Box0201 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0201_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_16_valid : leaf_relativeHlawka330Band0Box0201_16.Valid model_relativeHlawka330Band0Box0201 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0201_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_17_valid : leaf_relativeHlawka330Band0Box0201_17.Valid model_relativeHlawka330Band0Box0201 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0201_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_18_valid : leaf_relativeHlawka330Band0Box0201_18.Valid model_relativeHlawka330Band0Box0201 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0201_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_19_valid : leaf_relativeHlawka330Band0Box0201_19.Valid model_relativeHlawka330Band0Box0201 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0201_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_20_valid : leaf_relativeHlawka330Band0Box0201_20.Valid model_relativeHlawka330Band0Box0201 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0201_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_21_valid : leaf_relativeHlawka330Band0Box0201_21.Valid model_relativeHlawka330Band0Box0201 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0201_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0201_22_valid : leaf_relativeHlawka330Band0Box0201_22.Valid model_relativeHlawka330Band0Box0201 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0201) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box0201_22 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0201 : tree_relativeHlawka330Band0Box0201.Valid model_relativeHlawka330Band0Box0201 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0201_0_valid,⟨leaf_relativeHlawka330Band0Box0201_1_valid,⟨leaf_relativeHlawka330Band0Box0201_2_valid,⟨leaf_relativeHlawka330Band0Box0201_3_valid,⟨⟨leaf_relativeHlawka330Band0Box0201_4_valid,leaf_relativeHlawka330Band0Box0201_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0201_6_valid,leaf_relativeHlawka330Band0Box0201_7_valid⟩⟩⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0201_8_valid,⟨leaf_relativeHlawka330Band0Box0201_9_valid,leaf_relativeHlawka330Band0Box0201_10_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0201_11_valid,leaf_relativeHlawka330Band0Box0201_12_valid⟩,leaf_relativeHlawka330Band0Box0201_13_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0201_14_valid,leaf_relativeHlawka330Band0Box0201_15_valid⟩,leaf_relativeHlawka330Band0Box0201_16_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0201_17_valid,leaf_relativeHlawka330Band0Box0201_18_valid⟩⟩,leaf_relativeHlawka330Band0Box0201_19_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0201_20_valid,leaf_relativeHlawka330Band0Box0201_21_valid⟩,leaf_relativeHlawka330Band0Box0201_22_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0201 (p : ℝ) (hpa : (529/160 : ℝ)≤p) (hpb : p≤(1059/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (699073747/581900000 : ℝ) (2583790557/1163800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0201.orders model_relativeHlawka330Band0Box0201.signs := by
    simpa only [model_relativeHlawka330Band0Box0201,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0201.orders model_relativeHlawka330Band0Box0201.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0201.orders model_relativeHlawka330Band0Box0201.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0201.caps j).Valid (529/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0200_1_valid
    · exact cap_relativeHlawka330Band0Box0200_3_valid
    · exact cap_relativeHlawka330Band0Box0200_4_valid
    · exact cap_relativeHlawka330Band0Box0201_3_valid
    · exact cap_relativeHlawka330Band0Box0201_4_valid
    · exact cap_relativeHlawka330Band0Box0200_5_valid
    · exact cap_relativeHlawka330Band0Box0200_6_valid
    · exact cap_relativeHlawka330Band0Box0200_9_valid
    · exact cap_relativeHlawka330Band0Box0200_10_valid
  have hExtra : model_relativeHlawka330Band0Box0201.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0201.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0201,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0201.signs i (model_relativeHlawka330Band0Box0201.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0201 p (529/160 : ℝ) (1059/320:ℚ) (1059/739:ℚ) supportGridRelative1059d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1059d320n128,support_relativeHlawka330Band0Box0201,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0201 valid_relativeHlawka330Band0Box0201
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (529/160 : ℝ)≤p) (hb : p≤(1059/320 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (699073747/581900000 : ℝ) (2583790557/1163800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0200 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0201 p ha hb X h he ht

#print axioms solution
