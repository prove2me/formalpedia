-- Prove2me | solution 1 for Hlawka320.b0r71
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:11:59.581263+00:00
-- url     : https://prove2.me/submissions/4c1269b7-7a25-4817-b10b-95e73b2d3678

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (257/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (301014465373/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1669212445429/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1551014465373/1250000000000 : ℝ) ^ (257/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1551014465373/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(257/80:ℚ)) ⟨1551014465373, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14077328168413/10000000000000 : ℝ) ^ (257/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14077328168413/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(257/80:ℚ)) ⟨14077328168413, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (257/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(15001057/12850000:ℚ),(36942423/16062500:ℚ),(709413/1000000:ℚ),(301014465373/1250000000000:ℚ),(1669212445429/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0Box0710_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(312523/100000000:ℚ),(312523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0710_0_valid : cap_relativeHlawka320Band0Box0710_0.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0710_0) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0710_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9971729770257/10000000000000:ℚ),(156127/50000000:ℚ),(1287071/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0710_1_valid : cap_relativeHlawka320Band0Box0710_1.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0710_1) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0710_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9971729770257/10000000000000:ℚ),(1287071/50000000:ℚ),(156127/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0710_2_valid : cap_relativeHlawka320Band0Box0710_2.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0710_2) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0710_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(312523/100000000:ℚ),(1443333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0710_3_valid : cap_relativeHlawka320Band0Box0710_3.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0710_3) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0710_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4985864887353/5000000000000:ℚ),(1287071/50000000:ℚ),(1442093/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0710_4_valid : cap_relativeHlawka320Band0Box0710_4.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0710_4) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0710_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4971755694333/5000000000000:ℚ),(2571933/100000000:ℚ),(2571933/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0710_5_valid : cap_relativeHlawka320Band0Box0710_5.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0710_5) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0710_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(1443333/100000000:ℚ),(312523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0710_6_valid : cap_relativeHlawka320Band0Box0710_6.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0710_6) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0710_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1443333/100000000:ℚ),(1443333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0710_7_valid : cap_relativeHlawka320Band0Box0710_7.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0710_7) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box0710_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985864887353/5000000000000:ℚ),(1442093/100000000:ℚ),(1287071/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box0710_8_valid : cap_relativeHlawka320Band0Box0710_8.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box0710_8) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0Box0710 : ChartReplay 128 123 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative129d40n128 (by decide) (129/89:ℚ) 11531033738336820284368548174888493196600024089968542578687025820662444673230471631452786553930214400075077676934644294729704527716559447764657063791873224862181485681963018829922191913667546823135880501746868391838596610301854436383775086951617468837328679552792008180980614794182670026578772824450918921358942727143702284278292106582271477762274039451550189271532394078937937051966886178604223252450973097208823230592021381944173112507893438041831094788181148301828565345881191465417190026219440165195614227815424986484650064441842487890467942523167836683609248547950178840372920846316703137706352202563257915327286088374799806727508988014011571515172715449215429688583795660273812182980133194821746630029497619030627833940860773239731374928259748373323090594514611263566272393532803831530938994891319237254371234552004257340538118533797911365859759155215511361133012837468950403930847245910339886441509556643863120345838685666298447390772659462464118791493352774705258508658100960738902256765541521552507448833365630531490069258538403759734723296663789076572723521880987082101208599449042831527208126120937471230506696202426666137688751262248216288180079165914134611160909139082002955845539992224025125701899044660541987392254690186454319954883379581409060969817264235826651414990114207760271311882167050227589645503789347996744143223474584856943163843613166138010043496589480003561503841701407128153900692796178868780683258057731425390023321131440623638302164086720492832914395131619638683026974260798330921051671157782277199939870077373654355428539751479187971209289769947630328077677981428607613541009031483259301709369685074865666803718778165738554008124973236128999007910279149916710540878932713045059493737991283715320317183911983351785014200524592749685317971088102406619533940815221501390929877084137498162412291122052947571891182910750645135712293676869093628729584654813830708372903403118805059535681672928280976410276082591428502388787326590419704341619764810299809245817058425820842284079889057714014062593890668830593306653446612415019182438724449034349391346474888474618488498966700901917291205751408500666936886916380346097508286731486076143648573744229432687990358956146477660654924295987064866189823498477382282718153055846605189517382076498174007054825724549071788133990363466370404561550009139800559405250960426233111919093382413576387096550399326172426518362724315365939144505017005194736145028997783001227016498480247683448536782039124597185387135606957252819252486241268824121115025223980860488068318055888330417558566601382606586599432346743413142767767707562467768447162563503483460391080483995341830392117938122163034547771759326806712030136793464285858868663525889982545219020307259541802850097634480918322192135566108918757467523162386034527920268780847317359820961331166238122360139227634334909830599400308896558696920804879609647762641999725865821503396991839227545816131412926258816592983466982304201685954305895040909051451104294799418676033732088672409517000691999017105809113121200854323329817886552476443258548363776375845214374670361716822344224400793078328271288382016560269168347277036742481508127162596712776431915388089026385448301090097772668 j.val
  caps := ![cap_relativeHlawka320Band0Box0710_0,cap_relativeHlawka320Band0Box0710_1,cap_relativeHlawka320Band0Box0710_2,cap_relativeHlawka320Band0Box0710_3,cap_relativeHlawka320Band0Box0710_4,cap_relativeHlawka320Band0Box0710_5,cap_relativeHlawka320Band0Box0710_6,cap_relativeHlawka320Band0Box0710_7,cap_relativeHlawka320Band0Box0710_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0Box0710_0 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3476604503043908062410829597447315535831840540568126439474567696153935430547782908242748815405302558474544854628008663551245759963748207728809905566856376628685942895869283127419827193346796091469535918983499627542238013605712728348738594263396608 (-5145447144939035709/1285000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_1 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3476219399163478405054156088985426674972891974348648426854898620090569941536807911963908077765169957765704445554862460699100105897853414536708802280669913996263886141162573520845532197947981790525182356074453970033968494086787945518064595207958658 (-20579508897915420345807/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_2 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3475927465156588850560558864917801625387241447786177244698625023216338567507198069757855400971413419190752947138342919176496692484317744578783057868106376591689141127351385524749334705298708169683758088566745006695369035489492713326387697807913216 (-2572222516302330009/642500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_3 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3475788765246998710807205934506068489167425569861926787799794587414189786068262682563645213622810699073528372078572217943101278565958973790513985528739247884752222906504368004311141900132422885974644664348536407729855868814149697890370585937449089 (-5144239829211278673/1285000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_4 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3475429057124662266542164330827054039762949281478229859417722687603050939275580607740144954549777291855741265083291167091222233705416083778476635061130193798925132121989470584414342548656223127242879832112609343058015635957199870599721274153029761 (-20574829500419118795807/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_5 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3474961150049379773936763679505925171144019320492149948386265945994756338156059114355517258963331102102623037059188679203734403135108597284477138127884124555039665888832060341005826073647050389462263951914409641778755964822610183131787385823355009 (-10286029851468565857/2570000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_6 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3475316690662695632257943920368912065369353025135453353690092272795662192278754277719148384968815131094321841301182330386704676127245175674314679789726816726158561767937329176215437011183783002409293116403696425626326952746002547901550870699569408 (-514354104844222191284607/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_7 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3475315622738509206329021031956372115021984048137013258293293509828214032804396263908069314346003979756206722583384665823016295539367065896259446257599423156601583826480027649707479545153200562295916810682428908125978856711669116680981802678354049 (-514353947106037208313561/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_8 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3474836411295008683851231828207779644834236334621265315956678701183682055902340808887056005365480017397746296405342363446775868650435568111209044174595574080242050607146966759302823801410296142470784814080291931214253006388868643458321227008221313 (-514283022662961249213561/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_9 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3474835916403312340270966338000382854055680467569780966688599808139928380652450916722592205981212119413533529758442770369281101686392319155001320177769329122906301232131983887474854164623962319460365174992416214150643884977942857535460718705049729 (-514282951774302166113561/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_10 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3476230521203176278546510025241276107089218590003345701258589479038862791009402749380217444904618222929898546468853021085517597577070608806119744370913053723835718964511786605391341213664665073759136549966448626093818582119922614609410133491089536 (-10289787218942989461/2570000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_11 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3476288944470258422163030103324073104755112102497220825134702830346788016173576292091963282226432601359794623731603381629834853414881974270581458550398856784110174909536796413683200647301512600176480626983291534170757593884995059753216175118086405 (-514498010754223729916727/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_12 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3475871594488781783291403694069104026579904749422501074031452207992502075356238022624492679936085603112299102888098668629743495312102858808113420489359863322381827020829425827315281828146211078333495307873326939908851884255924137171221705797529858 (-128609058373607522222151/32125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_13 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3475947469199886885986920560267540621368617041280341534597437762667499556398158152843622598370114377538110006365917554101381780989479138169977632106885434709695764609538544015201454675081069926922730006410061656454323557433272950492015264705147141 (-514447470732564248295681/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_14 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3475118213045591899100217613690643989209171754611267499349877246327968929051785839793538242350966972430517834558537963972748371548647287796383130004413364533112201668186378328708249755775727931005672632850716392981203547137561353532139208664625283 (-1285811843218838331/321250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_15 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3475693433478152955977912377421091418515620518046127375693518864341035493757905276840150905635307537135032582891864660367906213593352674470599546246518790709182675452251485898847100779567946478556018613118307593954695665037634202512051692846575877 (-257204933443052834130951/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_16 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3475431557630074088038673885713398933844297135755860724384742318163662363545779561369534848352329795071762959685455483010628604506348817968384594066403159276753965879709263880712990677024051937014757788535273964857790261727087595898874035383599232 (-5143711169891444187/1285000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_17 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3474961462612556603590382186584467260820112566232641533048014117059546847161636412134548749227346858567570825932249969858687246418041256752499127784814746776848994076961707113564994696327265210904578281460260139457640624743864539604792570365759619 (-25715076671375231604867/6425000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_18 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3475875293153037568951853990067265772013538691388727453822499017765720592210386051967156815220711814705316262785779774116649928909174343358764055620782217289550617503869061136155588578992429072336445284279915856220083766955325086567856665478689029 (-20577471750846286832193/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_19 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3475626232395197055462052938283553053192751867327750407381141918904929091747617716711486963044544844789555036306150993363178418738025067665688335550077658063766211127560001304934516123431088122696991250013610708498892853862522962907433389775253765 (-514399936258164674196003/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box0710_20 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3476375342141640607147840166252282823698931466658155561174772270316824340264565297714423734349650356745959902030762268151934843195885131788666748506681931443353173099028942952119234374255926030584703373560876880599660460245968367735048269067841799 (-102902158259500236335673/25700000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0Box0710 : ChartTree 123 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0Box0710_0)
              (.leaf leaf_relativeHlawka320Band0Box0710_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0Box0710_2)
              (.leaf leaf_relativeHlawka320Band0Box0710_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0Box0710_4)
            (.leaf leaf_relativeHlawka320Band0Box0710_5)))
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band0Box0710_6)
            (.leaf leaf_relativeHlawka320Band0Box0710_7))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band0Box0710_8)
            (.leaf leaf_relativeHlawka320Band0Box0710_9))))
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0Box0710_10)
              (.leaf leaf_relativeHlawka320Band0Box0710_11))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0Box0710_12)
              (.leaf leaf_relativeHlawka320Band0Box0710_13)))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band0Box0710_14)
            (.leaf leaf_relativeHlawka320Band0Box0710_15)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0Box0710_16)
            (.leaf leaf_relativeHlawka320Band0Box0710_17))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0Box0710_18)
            (.leaf leaf_relativeHlawka320Band0Box0710_19)))))
    (.leaf leaf_relativeHlawka320Band0Box0710_20)

private def supportIndex_relativeHlawka320Band0Box0710 {n : ℕ} (start : ℕ) (h : start+n≤123)
    (j : Fin n) : Fin 123 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0Box0710_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0Box0710.support (supportIndex_relativeHlawka320Band0Box0710 0 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box0710_through123 : ∀ j : Fin 59, ((model_relativeHlawka320Band0Box0710.support (supportIndex_relativeHlawka320Band0Box0710 64 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box0710 : ∀ j, ((model_relativeHlawka320Band0Box0710.support j).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box0710 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box0710_through64 a
    rwa [hEq] at hValid
  by_cases ht123 : j.val<123
  · let a : Fin 59 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box0710 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box0710_through123 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0Box0710_0_valid : leaf_relativeHlawka320Band0Box0710_0.Valid model_relativeHlawka320Band0Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0Box0710_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_1_valid : leaf_relativeHlawka320Band0Box0710_1.Valid model_relativeHlawka320Band0Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0Box0710_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_2_valid : leaf_relativeHlawka320Band0Box0710_2.Valid model_relativeHlawka320Band0Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0Box0710_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_3_valid : leaf_relativeHlawka320Band0Box0710_3.Valid model_relativeHlawka320Band0Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0Box0710_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_4_valid : leaf_relativeHlawka320Band0Box0710_4.Valid model_relativeHlawka320Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0Box0710_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_5_valid : leaf_relativeHlawka320Band0Box0710_5.Valid model_relativeHlawka320Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band0Box0710_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_6_valid : leaf_relativeHlawka320Band0Box0710_6.Valid model_relativeHlawka320Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0Box0710_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_7_valid : leaf_relativeHlawka320Band0Box0710_7.Valid model_relativeHlawka320Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0Box0710_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_8_valid : leaf_relativeHlawka320Band0Box0710_8.Valid model_relativeHlawka320Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0Box0710_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_9_valid : leaf_relativeHlawka320Band0Box0710_9.Valid model_relativeHlawka320Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0Box0710_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_10_valid : leaf_relativeHlawka320Band0Box0710_10.Valid model_relativeHlawka320Band0Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0Box0710_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_11_valid : leaf_relativeHlawka320Band0Box0710_11.Valid model_relativeHlawka320Band0Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0Box0710_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_12_valid : leaf_relativeHlawka320Band0Box0710_12.Valid model_relativeHlawka320Band0Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0Box0710_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_13_valid : leaf_relativeHlawka320Band0Box0710_13.Valid model_relativeHlawka320Band0Box0710 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0Box0710_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_14_valid : leaf_relativeHlawka320Band0Box0710_14.Valid model_relativeHlawka320Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band0Box0710_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_15_valid : leaf_relativeHlawka320Band0Box0710_15.Valid model_relativeHlawka320Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0Box0710_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_16_valid : leaf_relativeHlawka320Band0Box0710_16.Valid model_relativeHlawka320Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band0Box0710_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_17_valid : leaf_relativeHlawka320Band0Box0710_17.Valid model_relativeHlawka320Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band0Box0710_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_18_valid : leaf_relativeHlawka320Band0Box0710_18.Valid model_relativeHlawka320Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band0Box0710_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_19_valid : leaf_relativeHlawka320Band0Box0710_19.Valid model_relativeHlawka320Band0Box0710 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band0Box0710_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box0710_20_valid : leaf_relativeHlawka320Band0Box0710_20.Valid model_relativeHlawka320Band0Box0710 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box0710) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band0Box0710_20 (by decide +kernel)

private theorem valid_relativeHlawka320Band0Box0710 : tree_relativeHlawka320Band0Box0710.Valid model_relativeHlawka320Band0Box0710 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0Box0710_0_valid,leaf_relativeHlawka320Band0Box0710_1_valid⟩,⟨leaf_relativeHlawka320Band0Box0710_2_valid,leaf_relativeHlawka320Band0Box0710_3_valid⟩⟩,⟨leaf_relativeHlawka320Band0Box0710_4_valid,leaf_relativeHlawka320Band0Box0710_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0Box0710_6_valid,leaf_relativeHlawka320Band0Box0710_7_valid⟩,⟨leaf_relativeHlawka320Band0Box0710_8_valid,leaf_relativeHlawka320Band0Box0710_9_valid⟩⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0Box0710_10_valid,leaf_relativeHlawka320Band0Box0710_11_valid⟩,⟨leaf_relativeHlawka320Band0Box0710_12_valid,leaf_relativeHlawka320Band0Box0710_13_valid⟩⟩,⟨leaf_relativeHlawka320Band0Box0710_14_valid,leaf_relativeHlawka320Band0Box0710_15_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0Box0710_16_valid,leaf_relativeHlawka320Band0Box0710_17_valid⟩,⟨leaf_relativeHlawka320Band0Box0710_18_valid,leaf_relativeHlawka320Band0Box0710_19_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0Box0710_20_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band0Box0710 (p : ℝ) (hpa : (257/80 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0Box0710.orders model_relativeHlawka320Band0Box0710.signs := by
    simpa only [model_relativeHlawka320Band0Box0710,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0Box0710.orders model_relativeHlawka320Band0Box0710.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0Box0710.orders model_relativeHlawka320Band0Box0710.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0Box0710.caps j).Valid (257/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0Box0710_0_valid
    · exact cap_relativeHlawka320Band0Box0710_1_valid
    · exact cap_relativeHlawka320Band0Box0710_2_valid
    · exact cap_relativeHlawka320Band0Box0710_3_valid
    · exact cap_relativeHlawka320Band0Box0710_4_valid
    · exact cap_relativeHlawka320Band0Box0710_5_valid
    · exact cap_relativeHlawka320Band0Box0710_6_valid
    · exact cap_relativeHlawka320Band0Box0710_7_valid
    · exact cap_relativeHlawka320Band0Box0710_8_valid
  have hExtra : model_relativeHlawka320Band0Box0710.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0Box0710.extra.bound := by
    simp only [model_relativeHlawka320Band0Box0710,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0Box0710.signs i (model_relativeHlawka320Band0Box0710.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0Box0710 p (257/80 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridRelative129d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative129d40n128,support_relativeHlawka320Band0Box0710,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0Box0710 valid_relativeHlawka320Band0Box0710
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (257/80 : ℝ)≤p) (hb : p≤(129/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0Box0710 p ha hb X h he ht

#print axioms solution
