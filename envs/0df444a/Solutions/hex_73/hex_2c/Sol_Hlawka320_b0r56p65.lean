-- Prove2me | solution 1 for Hlawka320.b0r56p65
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:36:14.389181+00:00
-- url     : https://prove2.me/submissions/e53e10d2-ad25-4527-a199-cb84e60d5058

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

def gridExponentsRelative129d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113435876920, 10113435876923), (10227267658717, 10227267658720), (10341493665761, 10341493665764),
  (10456112238340, 10456112238343), (10571121736270, 10571121736273), (10686520538523, 10686520538526), (10802307042862, 10802307042865),
  (10918479665483, 10918479665486), (11035036840667, 11035036840670), (11151977020449, 11151977020452), (11269298674285, 11269298674288),
  (11387000288730, 11387000288733), (11505080367132, 11505080367135), (11623537429321, 11623537429324), (11742370011319, 11742370011322),
  (11861576665044, 11861576665047), (11981155958034, 11981155958037), (12101106473168, 12101106473171), (12221426808400, 12221426808403),
  (12342115576493, 12342115576496), (12463171404769, 12463171404772), (12584592934857, 12584592934860), (12706378822446, 12706378822449),
  (12828527737053, 12828527737056), (12951038361787, 12951038361790), (13073909393121, 13073909393124), (13197139540674, 13197139540677),
  (13320727526993, 13320727526996), (13444672087339, 13444672087342), (13568971969483, 13568971969486), (13693625933503, 13693625933506),
  (13818632751585, 13818632751588), (13943991207833, 13943991207836), (14069700098074, 14069700098077), (14195758229680, 14195758229683),
  (14322164421383, 14322164421386), (14448917503099, 14448917503102), (14576016315754, 14576016315757), (14703459711117, 14703459711120),
  (14831246551631, 14831246551634), (14959375710254, 14959375710257), (15087846070298, 15087846070301), (15216656525273, 15216656525276),
  (15345805978736, 15345805978739), (15475293344143, 15475293344146), (15605117544699, 15605117544702), (15735277513218, 15735277513221),
  (15865772191983, 15865772191986), (15996600532606, 15996600532609), (16127761495897, 16127761495900), (16259254051727, 16259254051730),
  (16391077178904, 16391077178907), (16523229865044, 16523229865047), (16655711106445, 16655711106448), (16788519907969, 16788519907972),
  (16921655282918, 16921655282921), (17055116252920, 17055116252923), (17188901847814, 17188901847817), (17323011105537, 17323011105540),
  (17457443072011, 17457443072014), (17592196801037, 17592196801040), (17727271354189, 17727271354192), (17862665800708, 17862665800711),
  (17998379217400, 17998379217403), (18134410688535, 18134410688538), (18270759305749, 18270759305752), (18407424167947, 18407424167950),
  (18544404381207, 18544404381210), (18681699058688, 18681699058691), (18819307320536, 18819307320539), (18957228293795, 18957228293798),
  (19095461112321, 19095461112324), (19234004916690, 19234004916693), (19372858854117, 19372858854120), (19512022078369, 19512022078372),
  (19651493749685, 19651493749688), (19791273034695, 19791273034698), (19931359106336, 19931359106339), (20071751143780, 20071751143783),
  (20212448332355, 20212448332358), (20353449863465, 20353449863468), (20494754934524, 20494754934527), (20636362748874, 20636362748877),
  (20778272515721, 20778272515724), (20920483450060, 20920483450063), (21062994772605, 21062994772608), (21205805709726, 21205805709729),
  (21348915493376, 21348915493379), (21492323361025, 21492323361028), (21636028555603, 21636028555606), (21780030325425, 21780030325428),
  (21924327924136, 21924327924139), (22068920610647, 22068920610650), (22213807649073, 22213807649076), (22358988308675, 22358988308678),
  (22504461863799, 22504461863802), (22650227593820, 22650227593823), (22796284783084, 22796284783087), (22942632720852, 22942632720855),
  (23089270701245, 23089270701248), (23236198023188, 23236198023191), (23383413990359, 23383413990362), (23530917911134, 23530917911137),
  (23678709098538, 23678709098541), (23826786870188, 23826786870191), (23975150548250, 23975150548253), (24123799459386, 24123799459389),
  (24272732934702, 24272732934705), (24421950309705, 24421950309708), (24571450924255, 24571450924258), (24721234122514, 24721234122517),
  (24871299252905, 24871299252908), (25021645668063, 25021645668066), (25172272724793, 25172272724796), (25323179784026, 25323179784029),
  (25474366210772, 25474366210775), (25625831374083, 25625831374086), (25777574647005, 25777574647008), (25929595406541, 25929595406544),
  (26081893033608, 26081893033611), (26234466912999, 26234466913002), (26387316433338, 26387316433341), (26540440987047, 26540440987050),
  (26693839970305, 26693839970308), (26847512783007, 26847512783010), (27001458828732, 27001458828735), (27155677514701, 27155677514704),
  (27310168251745, 27310168251748)
]

def supportGridRelative129d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative129d40n128[i.val]!⟩

theorem supportGridValidRelative129d40n128 : supportGridRelative129d40n128.Valid (129/89:ℚ) (129/89:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (103/32 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2402918277323/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (832532544203/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12402918277323/10000000000000 : ℝ) ^ (103/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12402918277323/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(103/32:ℚ)) ⟨12402918277323, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14067983365729/10000000000000 : ℝ) ^ (103/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14067983365729/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(103/32:ℚ)) ⟨14067983365729, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (103/32 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(6023303/5150000:ℚ),(14773617/6437500:ℚ),(709413/1000000:ℚ),(2402918277323/10000000000000:ℚ),(832532544203/5000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560650_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(307891/100000000:ℚ),(307891/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560650_0_valid : cap_relativeHlawka320Band0BoxCap560650_0.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560650_0) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560650_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1246499199603/1250000000000:ℚ),(76907/25000000:ℚ),(2548403/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560650_1_valid : cap_relativeHlawka320Band0BoxCap560650_1.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560650_1) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560650_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1246499199603/1250000000000:ℚ),(2548403/100000000:ℚ),(76907/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560650_2_valid : cap_relativeHlawka320Band0BoxCap560650_2.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560650_2) (p:=(103/32:ℚ)) (caps:=![⟨(6196537877/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(6196537877/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560650_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(307891/100000000:ℚ),(1428147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560650_3_valid : cap_relativeHlawka320Band0BoxCap560650_3.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560650_3) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560650_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1428147/100000000:ℚ),(307891/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560650_4_valid : cap_relativeHlawka320Band0BoxCap560650_4.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560650_4) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(6196537877/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560650_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1246499199603/1250000000000:ℚ),(285387/20000000:ℚ),(2548403/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560650_5_valid : cap_relativeHlawka320Band0BoxCap560650_5.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560650_5) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(28844260663/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560650_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1246499199603/1250000000000:ℚ),(2548403/100000000:ℚ),(285387/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560650_6_valid : cap_relativeHlawka320Band0BoxCap560650_6.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560650_6) (p:=(103/32:ℚ)) (caps:=![⟨(6196537877/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(28844260663/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560650_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2486009483577/2500000000000:ℚ),(1273121/50000000:ℚ),(1273121/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560650_7_valid : cap_relativeHlawka320Band0BoxCap560650_7.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560650_7) (p:=(103/32:ℚ)) (caps:=![⟨(6196537877/5000000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(6196537877/5000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(6196537877/5000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(28844260663/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560650 : ChartReplay 128 89 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative129d40n128 (by decide) (129/89:ℚ) 693855201610556260231628128373551019333016854364410355678656659681820540483079901767924257096938640723961355999874262961322376394938090525378226690668346995633410768666285981876777510848844066770719975231293809291999606223492393086629716031500691306611190249716670553498964300746144905999397436380667661612167663509399681776230397566948964538349843303341084892854765239693391112949465956105622965703226247100660907931803860848631011526213823027290309738074092921527588631134084469139314053965510860046963742732921636147135207270187733192514783790633879223148423056888232652155990618571253878865038576949952607669705147814372971885655080518518313627002915194760972789460722843169592759055214190446492140818980297783450093515027864058877204046803241581156844412174512455710407818551255930749932608784742265580565931861384169581682908570285304091434024599809415343682043882387939785488643490911951463991274749670292267337667308419047685340071366813062837847801778825555367635727191957776410968874728912565085989320599544439758954370625346495839978181976827062976147054365835351103641120350379338966980057717300011275554836119697842562334597245972914610994034189456880757702439930366615393803999938539342507054966237856224113419392178775432569491924169437532256249215470464589799028928240227358852161803731766589799031058330037264995520634427786508621007750646519244229478706495358747053708205827838361707687365397062778010227258016017109921721327067686236104449186551494023561458376866609696899197118626103510163191325424657854285666505826771945934606708072730518914504028059422662022305026062458143732257272032312392070004101822105274070253548888603819194222422369738271228451622984988175322211774446594462116860080287574633156954533268619376743817681792848199858909329608565252860243750605144594160930869028133408709131122722051470456299551583002353827091865141680123502916433098786995213918443080493584894981993666965006576472250169078414664853018566467306769631738183331376236909225373272529774280336955860578194963044333592943711112098398861889681855281427975403025471066424331725117448011163677060064471728424347643684818101871749059924883896573288296818173915289980135169913719987966385312322432974310699666597707895594998741057499305642666070915618200179592897559812959349388911429089457138026746020 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560650_0,cap_relativeHlawka320Band0BoxCap560650_1,cap_relativeHlawka320Band0BoxCap560650_2,cap_relativeHlawka320Band0BoxCap560650_3,cap_relativeHlawka320Band0BoxCap560650_4,cap_relativeHlawka320Band0BoxCap560650_5,cap_relativeHlawka320Band0BoxCap560650_6,cap_relativeHlawka320Band0BoxCap560650_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560650_0 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3486802605992644593456188706865323457704877534620967477120615915894070626321145427604842929925977302869035142347705430326936442419317264320675899852800420022269704122412675411764604880776547462529338357515184610557923946302239944143147548995756162 (-5170580449341467132153/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_1 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3485699023557071693585001199476444989774762607362539047984139666891655111896362103412324969379703348389482420497720935665503190562175036386145251704963897890272809664360787356729116338782030394331954663714393758236130423419127690295341392746627328 (-10337887790532900648669/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_2 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3487118893880373503948827389802374483754018432692333539478184749243778063713161406722786736071791281969034234070864579894915717420274129241011276010543662587548848325128576329322747789032054611173640326359844631583271641990040177443048459137990784 (-10342099141474842681597/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_3 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3485772475903559098403483521122598534206951291735268055201196613237711105606243573202424953393020525874552595920250155562393555813219611659172527268804593604382157113007299017783569679842448072960382270399748416530452020882761589230567729228529924 (-5169052821360757806939/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_4 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3470894156137019682172588048079676835283812031126461568150864106460697130352316937037994149680937462957858862291472580708855819549864050574600139060443045216104173155309503110110768332548305823677064266472458122990783308732895113064638654745100418 (-10293979588500108265903/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_5 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3487985631568922105321788533858265051751381665523110368494881810386243451001667202183745121362707188844207952322422684455815143952640970240433932925015338419303989657329544073484830734948108602777220051855597592926892101612094390796618264899862788 (-5172334733521731524439/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_6 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3470463235704294597645044439480937569221059448240637033855312284982155835022847010717923781679203361778232046666462778338860540805890156638978127614099134945244871233030157875507130515441447063334488461093343671317505489101684425692078986697252994 (-411708061030483303119/103000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_7 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3487820676352502715990301299009361523166271428794859189293619250153278065963425752843030431781123643728182217626127837974228072288923102714174451985375685079348980242522604948797855162536607182525713255925099219755287092631377864764015234375074048 (-40406954446868332137/10058593750000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_8 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3485852700452204567192390563354886003078458286049065694895027391018699423719518764608638772006896306989267600548909125480121503759867082941886165951519008101920347361596020240397055118255923585999610657655780455380091588934706278859679344425037952 (-2584585936347476644893/643750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_9 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3486814457346422026861528602639829142397194148577878589637246690244848887294673800449779807220074092040050695547927412494011738050816816756272286869396304248978855897244790325556830489657737900540622716785888177891752572577138021555496778755326212 (-10341196026209360594097/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_10 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3487679658266019385657601191131762504995248447211036767721957415942175308628527892509081172359122500311999042268422074343399383315659505505913746224111067869689243985133493776040450695285688189700984932410012701355860182880192693581730647384899844 (-1034376201107874099693/257500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_11 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3485761848755556504564239624893970015199901953746360149985123353757844836014775525996687648108569507813005329502910836370440061683531765727733641602698777703926981477321041400950330251365164507242021107701966790242183544834497780197665858476687620 (-1292259273343239871837/321875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_12 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3487031428284804146474757911170222539164234811457523115841327558784418566045211821807673732654680081235693580631188594965970370052830299317906101302137606608736744927194764880540136056073825549390702465070166797791072446641734544549019409840201858 (-4136735835502416309/1030000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_13 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3487742379276778771033250153236222254297906396013707341732113641218242326818633194745876005723105950366391136987130340967989948253651981057274470853591859329803236849190858891869344879253688721057936033655024126756106747523305773568774760041136384 (-10343948154319139861331/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_14 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3485956054675914100334009572258715241191253002182694983997934724379321242916245764180730204476916533101140339975711990644860577976479437464317569454240155697979011349223019669160497217592447152678228623971517777304655703758746703320174387969761408 (-2584662565190919029161/643750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_15 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3487996779655552164499590909432665252503474831368543655391153432484493978040640494700651570150918016029857097327558506288474278940781424862902241669482430133814757568331629332563858826860317671128110082633921909379620071039689998721218037697593604 (-10344702711630864815903/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560650_16 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 3487523064114572181699088181112614613932197000003160172453375680120181519239166131475603460069311166664537942365674943024239803337625739646453517179546368647627824292034239434910355433869659031783569351460423614355946937985118665283032463508553858 (-646456106982388675259/160937500000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560650 : ChartTree 89 8 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560650_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560650_1))
            (.leaf leaf_relativeHlawka320Band0BoxCap560650_2))
          (.leaf leaf_relativeHlawka320Band0BoxCap560650_3))
        (.leaf leaf_relativeHlawka320Band0BoxCap560650_4))
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band0BoxCap560650_5)
        (.leaf leaf_relativeHlawka320Band0BoxCap560650_6)))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560650_7)
              (.leaf leaf_relativeHlawka320Band0BoxCap560650_8))
            (.leaf leaf_relativeHlawka320Band0BoxCap560650_9))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560650_10)
            (.leaf leaf_relativeHlawka320Band0BoxCap560650_11)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560650_12))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560650_13)
            (.leaf leaf_relativeHlawka320Band0BoxCap560650_14))
          (.leaf leaf_relativeHlawka320Band0BoxCap560650_15))
        (.leaf leaf_relativeHlawka320Band0BoxCap560650_16)))

private def supportIndex_relativeHlawka320Band0BoxCap560650 {n : ℕ} (start : ℕ) (h : start+n≤89)
    (j : Fin n) : Fin 89 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560650_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560650.support (supportIndex_relativeHlawka320Band0BoxCap560650 0 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560650_through89 : ∀ j : Fin 25, ((model_relativeHlawka320Band0BoxCap560650.support (supportIndex_relativeHlawka320Band0BoxCap560650 64 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560650 : ∀ j, ((model_relativeHlawka320Band0BoxCap560650.support j).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560650 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560650_through64 a
    rwa [hEq] at hValid
  by_cases ht89 : j.val<89
  · let a : Fin 25 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560650 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560650_through89 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560650_0_valid : leaf_relativeHlawka320Band0BoxCap560650_0.Valid model_relativeHlawka320Band0BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560650_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_1_valid : leaf_relativeHlawka320Band0BoxCap560650_1.Valid model_relativeHlawka320Band0BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560650_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_2_valid : leaf_relativeHlawka320Band0BoxCap560650_2.Valid model_relativeHlawka320Band0BoxCap560650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560650_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_3_valid : leaf_relativeHlawka320Band0BoxCap560650_3.Valid model_relativeHlawka320Band0BoxCap560650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560650_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_4_valid : leaf_relativeHlawka320Band0BoxCap560650_4.Valid model_relativeHlawka320Band0BoxCap560650 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560650_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_5_valid : leaf_relativeHlawka320Band0BoxCap560650_5.Valid model_relativeHlawka320Band0BoxCap560650 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560650_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_6_valid : leaf_relativeHlawka320Band0BoxCap560650_6.Valid model_relativeHlawka320Band0BoxCap560650 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560650_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_7_valid : leaf_relativeHlawka320Band0BoxCap560650_7.Valid model_relativeHlawka320Band0BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560650_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_8_valid : leaf_relativeHlawka320Band0BoxCap560650_8.Valid model_relativeHlawka320Band0BoxCap560650 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560650_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_9_valid : leaf_relativeHlawka320Band0BoxCap560650_9.Valid model_relativeHlawka320Band0BoxCap560650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560650_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_10_valid : leaf_relativeHlawka320Band0BoxCap560650_10.Valid model_relativeHlawka320Band0BoxCap560650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560650_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_11_valid : leaf_relativeHlawka320Band0BoxCap560650_11.Valid model_relativeHlawka320Band0BoxCap560650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560650_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_12_valid : leaf_relativeHlawka320Band0BoxCap560650_12.Valid model_relativeHlawka320Band0BoxCap560650 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560650_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_13_valid : leaf_relativeHlawka320Band0BoxCap560650_13.Valid model_relativeHlawka320Band0BoxCap560650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560650_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_14_valid : leaf_relativeHlawka320Band0BoxCap560650_14.Valid model_relativeHlawka320Band0BoxCap560650 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560650_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_15_valid : leaf_relativeHlawka320Band0BoxCap560650_15.Valid model_relativeHlawka320Band0BoxCap560650 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560650_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560650_16_valid : leaf_relativeHlawka320Band0BoxCap560650_16.Valid model_relativeHlawka320Band0BoxCap560650 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560650) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560650_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560650 : tree_relativeHlawka320Band0BoxCap560650.Valid model_relativeHlawka320Band0BoxCap560650 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560650_0_valid,leaf_relativeHlawka320Band0BoxCap560650_1_valid⟩,leaf_relativeHlawka320Band0BoxCap560650_2_valid⟩,leaf_relativeHlawka320Band0BoxCap560650_3_valid⟩,leaf_relativeHlawka320Band0BoxCap560650_4_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560650_5_valid,leaf_relativeHlawka320Band0BoxCap560650_6_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560650_7_valid,leaf_relativeHlawka320Band0BoxCap560650_8_valid⟩,leaf_relativeHlawka320Band0BoxCap560650_9_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560650_10_valid,leaf_relativeHlawka320Band0BoxCap560650_11_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560650_12_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560650_13_valid,leaf_relativeHlawka320Band0BoxCap560650_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560650_15_valid⟩,leaf_relativeHlawka320Band0BoxCap560650_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560650 (p : ℝ) (hpa : (103/32 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (6023303/5150000 : ℝ) (14773617/6437500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560650.orders model_relativeHlawka320Band0BoxCap560650.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560650,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560650.orders model_relativeHlawka320Band0BoxCap560650.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560650.orders model_relativeHlawka320Band0BoxCap560650.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560650.caps j).Valid (103/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560650_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560650.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560650.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560650,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560650.signs i (model_relativeHlawka320Band0BoxCap560650.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560650 p (103/32 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridRelative129d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative129d40n128,support_relativeHlawka320Band0BoxCap560650,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560650 valid_relativeHlawka320Band0BoxCap560650
private def cap_relativeHlawka320Band0BoxCap560651_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1428147/100000000:ℚ),(1428147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560651_6_valid : cap_relativeHlawka320Band0BoxCap560651_6.Valid (103/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560651_6) (p:=(103/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28844260663/2500000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28844260663/2500000000000:ℚ),(28844260663/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560651 : ChartReplay 128 145 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative129d40n128 (by decide) (129/89:ℚ) 3959871893069824807198633274488120786625207402086680864721044078432032308931520284423110038938360609328053312417284995277698342294355396170864697231368910266077937416745749452515743529242874889113885340552027120807512120825615873780621438202779693470770317073477375693086715410044709509759624335844736307540711745083524172581603480014641654293240195173374820224404299365184015326271446426099141106126640996625573735935795946244135549744377780405326560092786079125679209394020893104936111027709571433312401999536976551337575972761292929540398057882997083598567477158380050434245969515352763337298961118397819651545770832982821966115380794131294081001721283536682441028403178870181885903799054817233571574033231595340748641488998919461649639198447434520447499273371179958401878834066529918022001687532781595759256107113594450183438566137993260814765062517578928841891511091519441877354187595153124741380572061532356662945824300420399573722638876764566854575623582081183928415448465162278131603821530060117911578409599953054844038487503746223703271201985143438200793202709818218175880081566972575899564744148183312422495218072648405838528409250560116188623693088595405563100034612332951573246178712980360601060442925237149999073032251453270207107448559664556952825370559815447294004402848281536529342086492438646718567509533992679854727123168520936045542287177374684993729429176981778892258771715110728706778039204840385467285635502274078871687257824930931406193986193673823956511870743398953329906496349019958812675124772576800681888638285900310793507753881933557156808650198554404085085481042118267569894637833479545947329363377735275760911269898315972486787831998645832391187469776706006589111189053082466176237476716420288678184373795929839991360599760462424686538334367104141272354128347489941308761372644409913585012330886652309048502012931009240027967365177684885190681342092867632306432249086428249410393616428578260229278798842460939864266288586556066441412869767549112190792146152847334133030239028746598411181844407927046977216813761803749781005132484259067556156450031897175054770546886569234172493501215673364195631882563879345590536002605661466610975433401958058410223158604439194936567256007516197107449542017052145780894020133854072471961793655019742755786386059925754888402035845796540369071142995469534260203297840812977256430508230348438985966937025642219415315742453293098420584722864058970146305945833874696104762468106336770626826682311296186115083509666130463344754139283738829868790521382551272878213773764966346311733689344116519424356205024675910869706893499815910342034011369215025057322611532752201011397660831882656504081964845399824101714897486815834818804295711203812630702029317418770595887702129149400752041838320011108233362945816902687005189317255664797595796094344083813621789500578226361916782212063856851231202699817775129102384437673535026553707077628159803858471654898361191350660921297384567293072258484070394626626427586952401752716494813601740839151054104067779099895735259942762790175367342154251182772084775329024642546754679010075477944992066859531752083031280465252545452033704695131629370970874999262694075330409112724312680637488317394454535084872397199616086381590707027506633976102151507098110923950921783901782072979360423433823154042155217535950046521890922218535199650083168881028689680715977493347068384181659474602567493184660078163015789227644086503978922533670482132213057905197914019775327630472296267074700297093625648716867406298980889195449093048246901739059724975294652214102790879061603045883101572899849753455308675723841813242768635314278506140371451706966638117380311740113180067775877553325614861882291205936250916212565048174655657915237379178137635097551264693055075717638705284080020548 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560650_0,cap_relativeHlawka320Band0BoxCap560650_1,cap_relativeHlawka320Band0BoxCap560650_2,cap_relativeHlawka320Band0BoxCap560650_7,cap_relativeHlawka320Band0BoxCap560650_5,cap_relativeHlawka320Band0BoxCap560650_4,cap_relativeHlawka320Band0BoxCap560651_6,cap_relativeHlawka320Band0BoxCap560650_3,cap_relativeHlawka320Band0BoxCap560650_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560651_0 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3487049530902112199344901268120247127232040441067331556603180922787705187432299972075930679004633919161525527487800341218020617104226090135275535500839854976568400300595699687096114885221433390037212750822151474172952410718262888700021420656804096 (-10341893308693567445903/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_1 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486815056425843595760936186381649148765403732375299647853448018724999814822202725902480855839087031174258607716765393085852265711778544052499935290949280146132678700695209392915791850210947094061085108474440181780899847870069851590657000476360960 (-1034119784814382893/257500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_2 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486430864188012129822230817998311753134656454758613125554604594050344451676361317245107585934087639981531777437523892057461905337607940012443216865308820338402238802013384555267011235853531363787605274057481811935746008496413874455030463091880064 (-10340058581778819686169/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_3 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486367778520213400389859285400216511646043817945425301927094805744160321802947098597237663220605152164425305812352197818897409814863023778522043878328883282047869890598279716660865309197851993423383690815049617580370073751939636245673930000236672 (-10339871255487092548403/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_4 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486607514476620223495740676205111493113614023559194617953478163149656388672931161669449440440952262242557501085056392548430995391791029918091362969692017373562536771808924293170277168187523616139910378838945379731727469697163806698693767662780672 (-10340582188114972620903/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_5 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486539037094026476414539749672770865369378063603847280582539955550288755408610556569938736016046151048618378371792221108311290117000328243094730826787986983083467168741620185174622414018458040535523457979947376907479335614180677556891463293976832 (-2585094794580513446661/643750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_6 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486176515903101501565863368811734636900100099747908749067963008788481318245093372405513910110100407946576260930438959426429935922173807604714783488728863991361589352185685353453130816067900230257659809266836188876718118637243394399754229000343680 (-10339304009873320975047/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_7 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486171957690110540568572021105589534282693236666691496379180123328508753897559168910059118250572361480208795416219439710020978876600466422136195964389345385611907621507925561941159703049847163494801804210617095077337596091198957323019236941144192 (-646205654632628046951/160937500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_8 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486821542111756951692800966549784977930489985670648946611244344491745396507442464020271322572981935858702975019410798799413519152148909495656605970702621416932746199225117696919121079881052759512077982924883311972533062649307479096794624660455680 (-10341217256577324780903/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_9 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486368377599634654375790885118295055153789686040260666647536480241044920665519225392341655639390623527451327640734537606559006873372016792947990871828462148410356490994378319825815264551859220394276651055208701747136952189421560801259464245506176 (-2584968266600837299893/643750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_10 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486916795739808274606369505892543477351035676063274151457830921235350068595957159448025641072737747702872509359208471089274959592151891792176883987481009643069424654900802768270656006862237436030593181854443566303841508850315278128480955795095808 (-10341499590345865631597/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_11 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486625643140860149111919904558774849122391388993509480663830729774727161705368240131001969099385662248435579617863580673573936629340953511796200822637252161048868280055401019259909474600076072122157786994274857753762260282431408907115919791735042 (-646289746063383018731/160937500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_12 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486553232671627693120355739975126378933643900221713875524805699554573648932507756070008797869071703226782014860906373607174779089247650792187632196940962431539811113708892085313011175054023588561895870844450163169435128425494218484312702976639232 (-646276334167285604817/160937500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_13 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486182376462661282997388990703323509433306958168693404649104003460602089864198619791856261393551862852359492454135767247416842347566778506908939587886564825471258821446019628889259762199455471780348836039180470867983617086377446970219251491872896 (-646207595854606597759/160937500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_14 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486788462508906349514661760367765105408429485051914234244094871683522352092034580767236976318869915805373461271558019306847397297570629459392871465498035885182038635084255127698787684311653505530180317864596922947630546044324127816715088570204416 (-10341118956591534678099/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_15 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486600690180599417593502729452436008884951698184030001235045666119117558734652102317031943180202842878650105889848702971848602101718150028470526893381236803561660156568984901183889112217556475248674400407800504950170206040314754571042681615139074 (-2585140520926486787531/643750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_16 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486529191353965407258532835171397175150848139468797640621791292082463245185716014653438146740007574058104272729007092131883287490591471429476767299969714128130185411818105861028576601252029274941882600189239674740803746176423202957810056324817026 (-10340350223163428051597/2575000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_17 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3487488525883565013963009127185135779479915414483055048753939406150578577027103576962968689424827096255585412466585127811309295879309854453090048434776991054845929538447450434899097097219065773839946932767970778299622312586276806400507932505129221 (-5171597604335787488403/1287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_18 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3478382206110486329759848633289427360244985556918640465650438958568812825199021189701337728492710100562568970094603380683019108193981340343319209428762589963470506831512640753980834624444732289795271126749669968267859959090339174419868025632641154 (-2579046921301809275411/643750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_19 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3485898230488254546802455339187837425234441186708128948176504314765030083551273859392516532383364002099824991077548649865663969419571419400731227273088771835789670652822020431404554212197741518852568623150730027228817006809096702938846631763230981 (-413539147906136492519/103000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_20 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3486521715884660108377993149535570864172824764527568363424455565658204141261308558978518553937093307079935710478902779421053400162312583010515172356690380284489396178632544313658112618904351922247604922867186211409021363730307571658808761063686405 (-1292541005763096767241/321875000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560651_21 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3483051639498698819396183599704919894026257443799772884897180821803189656992812730415138608573499762769154645561775186811213705916749466929328361394200431946971602329658417141185110062635645230944518567254038249809098475723452315716845990884941954 (-2582509082428360687911/643750000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560651 : ChartTree 145 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_3)))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_4)
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_5))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_6)
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_7))))
        (.split 1 false
          (.split 2 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_8)
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_9))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_10)
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_11)))
          (.split 2 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_12)
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_13))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_14)
              (.leaf leaf_relativeHlawka320Band0BoxCap560651_15)))))
      (.leaf leaf_relativeHlawka320Band0BoxCap560651_16))
    (.split 2 false
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band0BoxCap560651_17)
        (.leaf leaf_relativeHlawka320Band0BoxCap560651_18))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560651_19)
          (.leaf leaf_relativeHlawka320Band0BoxCap560651_20))
        (.leaf leaf_relativeHlawka320Band0BoxCap560651_21)))

private def supportIndex_relativeHlawka320Band0BoxCap560651 {n : ℕ} (start : ℕ) (h : start+n≤145)
    (j : Fin n) : Fin 145 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560651_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560651.support (supportIndex_relativeHlawka320Band0BoxCap560651 0 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560651_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560651.support (supportIndex_relativeHlawka320Band0BoxCap560651 64 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560651_through145 : ∀ j : Fin 17, ((model_relativeHlawka320Band0BoxCap560651.support (supportIndex_relativeHlawka320Band0BoxCap560651 128 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560651 : ∀ j, ((model_relativeHlawka320Band0BoxCap560651.support j).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560651 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560651_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560651 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560651_through128 a
    rwa [hEq] at hValid
  by_cases ht145 : j.val<145
  · let a : Fin 17 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560651 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560651_through145 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560651_0_valid : leaf_relativeHlawka320Band0BoxCap560651_0.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560651_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_1_valid : leaf_relativeHlawka320Band0BoxCap560651_1.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560651_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_2_valid : leaf_relativeHlawka320Band0BoxCap560651_2.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560651_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_3_valid : leaf_relativeHlawka320Band0BoxCap560651_3.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560651_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_4_valid : leaf_relativeHlawka320Band0BoxCap560651_4.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560651_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_5_valid : leaf_relativeHlawka320Band0BoxCap560651_5.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560651_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_6_valid : leaf_relativeHlawka320Band0BoxCap560651_6.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560651_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_7_valid : leaf_relativeHlawka320Band0BoxCap560651_7.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560651_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_8_valid : leaf_relativeHlawka320Band0BoxCap560651_8.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560651_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_9_valid : leaf_relativeHlawka320Band0BoxCap560651_9.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560651_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_10_valid : leaf_relativeHlawka320Band0BoxCap560651_10.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560651_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_11_valid : leaf_relativeHlawka320Band0BoxCap560651_11.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560651_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_12_valid : leaf_relativeHlawka320Band0BoxCap560651_12.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560651_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_13_valid : leaf_relativeHlawka320Band0BoxCap560651_13.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560651_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_14_valid : leaf_relativeHlawka320Band0BoxCap560651_14.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560651_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_15_valid : leaf_relativeHlawka320Band0BoxCap560651_15.Valid model_relativeHlawka320Band0BoxCap560651 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560651_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_16_valid : leaf_relativeHlawka320Band0BoxCap560651_16.Valid model_relativeHlawka320Band0BoxCap560651 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560651_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_17_valid : leaf_relativeHlawka320Band0BoxCap560651_17.Valid model_relativeHlawka320Band0BoxCap560651 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560651_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_18_valid : leaf_relativeHlawka320Band0BoxCap560651_18.Valid model_relativeHlawka320Band0BoxCap560651 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560651_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_19_valid : leaf_relativeHlawka320Band0BoxCap560651_19.Valid model_relativeHlawka320Band0BoxCap560651 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560651_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_20_valid : leaf_relativeHlawka320Band0BoxCap560651_20.Valid model_relativeHlawka320Band0BoxCap560651 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560651_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560651_21_valid : leaf_relativeHlawka320Band0BoxCap560651_21.Valid model_relativeHlawka320Band0BoxCap560651 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560651) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560651_21 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560651 : tree_relativeHlawka320Band0BoxCap560651.Valid model_relativeHlawka320Band0BoxCap560651 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560651_0_valid,leaf_relativeHlawka320Band0BoxCap560651_1_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560651_2_valid,leaf_relativeHlawka320Band0BoxCap560651_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560651_4_valid,leaf_relativeHlawka320Band0BoxCap560651_5_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560651_6_valid,leaf_relativeHlawka320Band0BoxCap560651_7_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560651_8_valid,leaf_relativeHlawka320Band0BoxCap560651_9_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560651_10_valid,leaf_relativeHlawka320Band0BoxCap560651_11_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560651_12_valid,leaf_relativeHlawka320Band0BoxCap560651_13_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560651_14_valid,leaf_relativeHlawka320Band0BoxCap560651_15_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560651_16_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560651_17_valid,leaf_relativeHlawka320Band0BoxCap560651_18_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560651_19_valid,leaf_relativeHlawka320Band0BoxCap560651_20_valid⟩,leaf_relativeHlawka320Band0BoxCap560651_21_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560651 (p : ℝ) (hpa : (103/32 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (6023303/5150000 : ℝ) (14773617/6437500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560651.orders model_relativeHlawka320Band0BoxCap560651.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560651,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560651.orders model_relativeHlawka320Band0BoxCap560651.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560651.orders model_relativeHlawka320Band0BoxCap560651.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560651.caps j).Valid (103/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560650_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560651_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560650_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560651.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560651.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560651,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560651.signs i (model_relativeHlawka320Band0BoxCap560651.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560651 p (103/32 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridRelative129d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative129d40n128,support_relativeHlawka320Band0BoxCap560651,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560651 valid_relativeHlawka320Band0BoxCap560651
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (103/32 : ℝ)≤p) (hb : p≤(129/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (6023303/5150000 : ℝ) (14773617/6437500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560650 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560651 p ha hb X h he ht

#print axioms solution
