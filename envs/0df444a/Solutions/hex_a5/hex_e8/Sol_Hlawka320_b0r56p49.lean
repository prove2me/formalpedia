-- Prove2me | solution 1 for Hlawka320.b0r56p49
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:10:55.284607+00:00
-- url     : https://prove2.me/submissions/2b2f2edf-b9e4-41ca-a8fb-e12b6adac7de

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
private def cap_relativeHlawka320Band0BoxCap560490_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(312523/100000000:ℚ),(312523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560490_0_valid : cap_relativeHlawka320Band0BoxCap560490_0.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560490_0) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560490_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(312523/100000000:ℚ),(1443333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560490_1_valid : cap_relativeHlawka320Band0BoxCap560490_1.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560490_1) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560490_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9971729770257/10000000000000:ℚ),(1287071/50000000:ℚ),(156127/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560490_2_valid : cap_relativeHlawka320Band0BoxCap560490_2.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560490_2) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560490_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9971729770257/10000000000000:ℚ),(156127/50000000:ℚ),(1287071/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560490_3_valid : cap_relativeHlawka320Band0BoxCap560490_3.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560490_3) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560490_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(1443333/100000000:ℚ),(312523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560490_4_valid : cap_relativeHlawka320Band0BoxCap560490_4.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560490_4) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560490_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4985864887353/5000000000000:ℚ),(1287071/50000000:ℚ),(1442093/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560490_5_valid : cap_relativeHlawka320Band0BoxCap560490_5.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560490_5) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560490_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4971755694333/5000000000000:ℚ),(2571933/100000000:ℚ),(2571933/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560490_6_valid : cap_relativeHlawka320Band0BoxCap560490_6.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560490_6) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560490_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985864887353/5000000000000:ℚ),(1442093/100000000:ℚ),(1287071/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560490_7_valid : cap_relativeHlawka320Band0BoxCap560490_7.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560490_7) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560490 : ChartReplay 128 91 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative129d40n128 (by decide) (129/89:ℚ) 4269855994700047291509459267478533154847967043907718258014125183634719282958739973875125551024742867615913706229800166529445956376753685883354490535312864621020209213011844701275518952938612447084665347640492384387516219831823959495485405776577676036120283702286896348850581548098924516548463985347374223194761727513366893793120132167360999860817873094205462150631369786138547326530068630481465705332141765598866713153255136962193287383407312105856597467721920408085208183037857597842598474399890414345651736791783035484589961429089247555813321317639161080236895966455337589150900821614197831462937110819367136006309477680495437809710695545980050600989306117138884403376815436098243670555264774062467859957210982384341471014117416808072508355356406104821356488774671992778644883702569332460768084289552205250972756590684150557803905387902633685217525833838875921006305013350394309742990555679475082156112431892053264031916085890998869252824545900100890267632685127088650005056524092026474891393343429901026018732101355389310025349448493849970597419895139368016303370699206685992690320653665498595940940731224094165607926477530045641271419864264074822317355560230455646570278559798924435279531153312317914504294043973511905899484822122900367294995764683416419648130237446773907879055432374279478356798132056037267089041371528482448364272912717457878300708294976237661606502884999899034423274817171624993632389186565933550130978550810059940128726365907140065980008872380682749571872579787294361872486332869743502129851910748341982601559347877390885693140781692561181734639856781607427412388260937308287390180493363230802132742268948411895884182836946827265546293324147366371571688014913445042397234477368286397464707400744552564727670349645714509580115206735270370273651860104366684046465827774950103039571890759999647288356410279698049754360189289271639406242665016396150005060476820244885185745332209362979575752846646286094228200345957427447896966945636410509058355560606284470222405434285126077220450165023931586494209998290473891849353995882877383200625000425715095288144635833749426738053272850824814761799663176107440001009933304030902647646656028585370661539993553824171290375109877865560981443863059740977331586996083174057275712025333174454787988865979976313674851855917289556598281350289124409826652336544146905655960895912241678236029136379315548 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560490_0,cap_relativeHlawka320Band0BoxCap560490_1,cap_relativeHlawka320Band0BoxCap560490_2,cap_relativeHlawka320Band0BoxCap560490_3,cap_relativeHlawka320Band0BoxCap560490_4,cap_relativeHlawka320Band0BoxCap560490_5,cap_relativeHlawka320Band0BoxCap560490_6,cap_relativeHlawka320Band0BoxCap560490_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560490_0 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3476516308134260521813519192738182990707406246613239876308344533354272091991586132684485037126774662033043623689383862800813807035251920754286970097711107192633824894090141698356947123664090396647363970846817115456319059306087094247555414616670337 (-20581266053067895580193/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_1 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3476118910102220141361287816187645667873617122615147328212868885161269154529277032895555167622164923184405356516737554085215640541578873252592782449379452644172276648704784638273423070658475733521848481481671017362448769730157224923405793805070594 (-128618213595039676922151/32125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_2 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3465788280366629792557393191879825577173229314980705508896604205480029675800188860235886443738507133330319073108757946923721698957229006463428828653988352173266499373417665651373722145291569645231756038604952161434012120978998863432279659381387522 (-256471943335470335908779/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_3 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3475813145174768317612953455288737368412859164246493880325322936113911535883988111982765938545608807387576990145532620529495939240808929253660168613110159825695006799185651483408502337452972944304433091964580295240690664632371993050844723453489410 (-514427594522630426566221/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_4 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3470898636209216566139592500064674142796023964441382910566305393705793158466590723393364360327168533212128201663807854251964675073741819504431119693734506231855379917700528796221770604253723857721793202918491229870052175472319671605547055677305092 (-64212528711282275142429/16062500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_5 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3474896631800355129772034242238163680986624423112853561393586514550100018866238515288555526242555263054875218090095166717217181066491204102035086742098191469931382964448787967603330833776020765772840722253048748486897613618017470912888258600366209 (-514291943256956577134607/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_6 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3474688360537053679842458840458934028668395699544522163240025681975616051534922235268258194580230441343529477721111533849074781829287221845715434558826470891557414578641029669554636040022774451206002090422526202359852691792137440578159429810778370 (-514261112466471092083779/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_7 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3474688412630916369052701549779211829092786668996947389781059249309840871069975707226547578914514978932539194535932795043806870723256550582826717790514640882751816298017755720544193375448720854008010261653234233704521103402727682554588664670318850 (-514261121601824904716727/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_8 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3467865262674746641121014262977117734962613713289894916813581699076034252183254720284234316429781689530298501498753505800024149776392050198313281410468742371397923118198943295762042186678381459436981827565054020578535251278683994994790645849780482 (-513251281780332310033779/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_9 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3470891994241714594535753242440293501487616991110794109638726150281110475488421748861438525563830573737381419637129807720909897794248407033097061319210563188954652031656237603860766505666411683799876344451167034360356008372894193523127121808584964 (-513699251430402346264389/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_10 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3474391269237751414360342486351370983454520857283752770477388849718090650202470937627419763136432581889625478911884075514352175077424964828565683773895596662094954078972514902950873341612151639954167675828343450561973283143189674287632241235939457 (-20568686248118548388193/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_11 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3475594533279709491991633285920528086243542374031955149358892636973355255403264258901124759549509850764778490798566492872368157453674000657889088190207581204075869571043702653976188965014768367085500438692622184745980226667122120662912342832173186 (-514395229345648910516727/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_12 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3468341504768069505294413109161368653712446130656212331401342690594128218826719322006891231010983666247825612884899454694242648659687553822089132478953982333679156113144039390612462734210644186984060177865460091087008162847712992182730426157195394 (-256660886467369272639477/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_13 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3470749908231045411249560852070742039266333061268894101232543835082460292205789850960279722593032915475197059664880603232445006921962140057871849057432387461951772566586834036614250773882484051890962142101479861778495564441183822817787003884138759 (-513678220142536718724957/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_14 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3473237598553137705057628681221652892742043461206319760275164566326159107901812364858371026467893823102537424780224285288916596145605337277102506113046308132009882692650666008340708132992977520601951245681728677278018826650657766366873087819272321 (-257023199920466705139891/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_15 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3476199290932454022108961235434288512136825739387742117679183149477333924420653159572266521130703924710214792765592480095170812717085126299529928159436624149584124329063240105311347916812747363004988180422633941647151494004287821943297443715874946 (-257242370583267867105951/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560490_16 : ReplayLeaf 91 8 := (decodeReplayLeaf 16 3470559609350394749682396706888439201631372543155951273810334266881099713231442093838542579959002055511722540743995147452723091881075955634332682682377949325070568135213022984016188553912036002209692929066236988444851183369963208022520035418054786 (-256825025754701900139891/64250000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560490 : ChartTree 91 8 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560490_0)
          (.split 1 true
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560490_1)
              (.leaf leaf_relativeHlawka320Band0BoxCap560490_2))
            (.leaf leaf_relativeHlawka320Band0BoxCap560490_3)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560490_4))
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560490_5)
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560490_6)
              (.leaf leaf_relativeHlawka320Band0BoxCap560490_7))
            (.leaf leaf_relativeHlawka320Band0BoxCap560490_8)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560490_9)))
    (.split 1 false
      (.split 2 true
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560490_10)
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560490_11)
            (.leaf leaf_relativeHlawka320Band0BoxCap560490_12)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560490_13))
      (.split 2 false
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560490_14)
          (.leaf leaf_relativeHlawka320Band0BoxCap560490_15))
        (.leaf leaf_relativeHlawka320Band0BoxCap560490_16)))

private def supportIndex_relativeHlawka320Band0BoxCap560490 {n : ℕ} (start : ℕ) (h : start+n≤91)
    (j : Fin n) : Fin 91 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560490_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560490.support (supportIndex_relativeHlawka320Band0BoxCap560490 0 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560490_through91 : ∀ j : Fin 27, ((model_relativeHlawka320Band0BoxCap560490.support (supportIndex_relativeHlawka320Band0BoxCap560490 64 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560490 : ∀ j, ((model_relativeHlawka320Band0BoxCap560490.support j).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560490 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560490_through64 a
    rwa [hEq] at hValid
  by_cases ht91 : j.val<91
  · let a : Fin 27 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560490 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560490_through91 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560490_0_valid : leaf_relativeHlawka320Band0BoxCap560490_0.Valid model_relativeHlawka320Band0BoxCap560490 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560490_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_1_valid : leaf_relativeHlawka320Band0BoxCap560490_1.Valid model_relativeHlawka320Band0BoxCap560490 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560490_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_2_valid : leaf_relativeHlawka320Band0BoxCap560490_2.Valid model_relativeHlawka320Band0BoxCap560490 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560490_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_3_valid : leaf_relativeHlawka320Band0BoxCap560490_3.Valid model_relativeHlawka320Band0BoxCap560490 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560490_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_4_valid : leaf_relativeHlawka320Band0BoxCap560490_4.Valid model_relativeHlawka320Band0BoxCap560490 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560490_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_5_valid : leaf_relativeHlawka320Band0BoxCap560490_5.Valid model_relativeHlawka320Band0BoxCap560490 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560490_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_6_valid : leaf_relativeHlawka320Band0BoxCap560490_6.Valid model_relativeHlawka320Band0BoxCap560490 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560490_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_7_valid : leaf_relativeHlawka320Band0BoxCap560490_7.Valid model_relativeHlawka320Band0BoxCap560490 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560490_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_8_valid : leaf_relativeHlawka320Band0BoxCap560490_8.Valid model_relativeHlawka320Band0BoxCap560490 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560490_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_9_valid : leaf_relativeHlawka320Band0BoxCap560490_9.Valid model_relativeHlawka320Band0BoxCap560490 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560490_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_10_valid : leaf_relativeHlawka320Band0BoxCap560490_10.Valid model_relativeHlawka320Band0BoxCap560490 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560490_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_11_valid : leaf_relativeHlawka320Band0BoxCap560490_11.Valid model_relativeHlawka320Band0BoxCap560490 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560490_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_12_valid : leaf_relativeHlawka320Band0BoxCap560490_12.Valid model_relativeHlawka320Band0BoxCap560490 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560490_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_13_valid : leaf_relativeHlawka320Band0BoxCap560490_13.Valid model_relativeHlawka320Band0BoxCap560490 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560490_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_14_valid : leaf_relativeHlawka320Band0BoxCap560490_14.Valid model_relativeHlawka320Band0BoxCap560490 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560490_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_15_valid : leaf_relativeHlawka320Band0BoxCap560490_15.Valid model_relativeHlawka320Band0BoxCap560490 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560490_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560490_16_valid : leaf_relativeHlawka320Band0BoxCap560490_16.Valid model_relativeHlawka320Band0BoxCap560490 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560490) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560490_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560490 : tree_relativeHlawka320Band0BoxCap560490.Valid model_relativeHlawka320Band0BoxCap560490 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560490_0_valid,⟨⟨leaf_relativeHlawka320Band0BoxCap560490_1_valid,leaf_relativeHlawka320Band0BoxCap560490_2_valid⟩,leaf_relativeHlawka320Band0BoxCap560490_3_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560490_4_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560490_5_valid,⟨⟨leaf_relativeHlawka320Band0BoxCap560490_6_valid,leaf_relativeHlawka320Band0BoxCap560490_7_valid⟩,leaf_relativeHlawka320Band0BoxCap560490_8_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560490_9_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560490_10_valid,⟨leaf_relativeHlawka320Band0BoxCap560490_11_valid,leaf_relativeHlawka320Band0BoxCap560490_12_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560490_13_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560490_14_valid,leaf_relativeHlawka320Band0BoxCap560490_15_valid⟩,leaf_relativeHlawka320Band0BoxCap560490_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560490 (p : ℝ) (hpa : (257/80 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560490.orders model_relativeHlawka320Band0BoxCap560490.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560490,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560490.orders model_relativeHlawka320Band0BoxCap560490.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560490.orders model_relativeHlawka320Band0BoxCap560490.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560490.caps j).Valid (257/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560490_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560490.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560490.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560490,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560490.signs i (model_relativeHlawka320Band0BoxCap560490.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560490 p (257/80 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridRelative129d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative129d40n128,support_relativeHlawka320Band0BoxCap560490,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560490 valid_relativeHlawka320Band0BoxCap560490
private def cap_relativeHlawka320Band0BoxCap560491_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(527/781250:ℚ),(312523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560491_1_valid : cap_relativeHlawka320Band0BoxCap560491_1.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560491_1) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(677227461/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(677227461/5000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560491_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(312523/100000000:ℚ),(527/781250:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560491_2_valid : cap_relativeHlawka320Band0BoxCap560491_2.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560491_2) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(677227461/5000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(677227461/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560491_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(624808541289/625000000000:ℚ),(557591/100000000:ℚ),(156247/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560491_3_valid : cap_relativeHlawka320Band0BoxCap560491_3.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560491_3) (p:=(257/80:ℚ)) (caps:=![⟨(677227461/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(677227461/5000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560491_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(624808541289/625000000000:ℚ),(156247/50000000:ℚ),(557591/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560491_4_valid : cap_relativeHlawka320Band0BoxCap560491_4.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560491_4) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(677227461/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(677227461/5000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560491_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1443333/100000000:ℚ),(1443333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560491_12_valid : cap_relativeHlawka320Band0BoxCap560491_12.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560491_12) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560491 : ChartReplay 128 142 13 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative129d40n128 (by decide) (129/89:ℚ) 4046960818198709561536941309166718000560330791511226815185628621872734757931751070422166773801316711984278539869934318635940549366447587876365013103245992182143601358490577227146687976305365016519428168560840792967473298228751928195829078946355086101891583730468791986058943841245614287798090393701625877839367596341114451623011704106168745878293056175692822008861100331348275463023901875291040802856422334452557906739793521279349065212996713182775031660633235149182024377524658017039042704424433928099314228499395742457012289940013663609584667425669221266181059447162146259948440136562882754783574455892104634982109660701234282153645806913460830003107653588214098928044235022469750631479065700395275183173775831173115400978112638802760735671988983948107614286249960988311126346547923891158673247252686631614728079752759027327829241628130981310145856413044910584263276986767477654205253276542900822398404134958777364496385129643399951007641301988012179282504313818709937004353808047823872137649306865465704835150120633594733355791994005609887144870530089104944187983457390983154440489279815334089535625939749515888237950174963682067646166395155409967931412837413867625340346043325418947782601890267258436915732077973204452744411441793205568656899792785322800915719533032492553484532480492162321921049463776099867697792382688775556061708349978732201128833291136947469960578380203906351622223056836260523421713041188892070257416429240317554712367668073840472447882646651625391611572451091446512201192277851268412591826040802711091713467443468431345605324409686635551589439900254592575986009108867014429970403607776383182934233474797800036799058668750875903357889110561295312167672080923986336015440289035980584193497461236212747284423880491876641537817389746396178948050895356574401304083150265342766513179571941323937953446876100210083708460311302670728866634739580602305096500647522093960336304992011854152835904047229605490162873745023617740532041282702115866566742236459554735933638175859467739958884531022810385656979580182875251295642700734507749173277454415768024615075861189231511473354067052430523692689324315966202271592121365487685810105579543698023222727869681966414357656052975528080561463984923790874373608215573501851242971329551502747520886888013340368255961973912231130567658233291612765629279126342751118052893010150144872689525328368079921526314993422193010595719927551009617543477240470985841697305745293691644967554430083861656987666874560092829192223103254139832055190506085428732198961975726220034415597076561431521367944594947660973677218276801564889454072589410623541770950405460622274699582460471667174105734772648903839855839009135245088143055497095287367695634510737480644354551169067548921712756485377876893312596737735533652413843671257160695003436608211024505434418959258764568381332004638164004351418499041117999445752442924349987320075287827127074319675709230158202681739832803733857586105900758193348665985363285624904419788743914150221551296222409710725438084323060651293738434868057840197603483210940435222091291033117722107282304557716676690668906907296582483725332900919177762644404984109087991430591168824819531521558384223315068329967584052621180223159103456629986350223755023716654308766091576498630792405540829163079447328623216319422543643235652599484359042596277860675113017308682255495151495521986554393179669253852243417081520632462551482514196372367455815661351088430968683691278934061462250740360872628627335226280690565874956691627552071711655214730057497515419687926661461189476908881180842509726515122751981151912937501880982413952019256844227082416893290237385314605437756969325266918958619042873076517028647312995439515533244 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560490_0,cap_relativeHlawka320Band0BoxCap560491_1,cap_relativeHlawka320Band0BoxCap560491_2,cap_relativeHlawka320Band0BoxCap560491_3,cap_relativeHlawka320Band0BoxCap560491_4,cap_relativeHlawka320Band0BoxCap560490_2,cap_relativeHlawka320Band0BoxCap560490_3,cap_relativeHlawka320Band0BoxCap560490_4,cap_relativeHlawka320Band0BoxCap560490_6,cap_relativeHlawka320Band0BoxCap560490_1,cap_relativeHlawka320Band0BoxCap560490_5,cap_relativeHlawka320Band0BoxCap560490_7,cap_relativeHlawka320Band0BoxCap560491_12]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560491_0 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3476556759018691218170531811300964017305965069657795302520880032560235472868295201503174351047732894810123098717583846728292058234419043419152550996714006671010309532743789666055608176146865063543581618883570001738312292344183846178473960278716672 (-20581505787702504583807/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_1 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3476716166238727458129451826466704132135686140866802160570398553105877654901806125626789324472392653039959519840974898356416896411534730577045826793291950411385097967981671977697633853774836336778054403267352556625533215516587892230106609498059010 (-10291224854554256578193/2570000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_2 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3475345915319702226319117550868611487778571686050782476222744865754196186216307309338764401063422472527616069103380103523651285103942689409181103424050870074599721569062649035783147761260928278278305279866957232777382611595720029352041205406650498 (-16073701234390982301679/4015625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_3 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3476205359867464788480474053314885271834185939450541329072746091880250140418653086817620201861134349652076057584143124239389225472111599820617186245346379024054349638375108438782175647175413792789028931241255992512574055517903757582035850017501440 (-1028971293546410667/257000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_4 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3476676887466208837691331485664542513305308900598569963599958364896224216282586717409714085291716237847222485832682175047909275909576603175483917426605084573397413510791384272635125907666735640201121566468876226430207387460213886815921886506643712 (-514555422066325188198903/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_5 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3476013706546382548717556079800186011994161151131171237849963648528780500886195768342780942982100085727149109021857687347203413943766917237720160801471665241383973993537166574006881119425654213763189404534984819060936606054690448803453809883598976 (-20578290622520373090193/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_6 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3475977006420070199800807211367628358229242225542618537575582390473419316557536980808848911303883335497650931687501197404367675165766561844819995805548729700211790700181081237213765329074293143266196392865114067418274209484793710542973574560362624 (-5144518364450493999/1285000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_7 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3475109044525746873470993432651362293471249638798513306355697516147804629708381778774776411519306321374823928170347630295187274145552528071566355717585998783065361384457604681477558531588375025899940392466711582376621562962461988129935103749648640 (-257161692261177858639477/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_8 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3474346989454407830530167027734213845793660859962820390548532796677398685659516137285022601327904368972409483443368626696906814835982422361469367796401772813214275724148265972075163767621330534090142591895690329574084400251686598242638149976440960 (-257105294587153464208779/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_9 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3476212600914388443122417850305176087745611039161635551351583209816025715095682113526865951414584836783489749396293191670556670321123346617972055111215865343684994484594984285012090124455929013088130927749612388084577403739240594999880176158503168 (-5144867092876743471/1285000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_10 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3476676861419277515548599025068573561252732015838227060413694097100327416884262413406674271775106322326140051369914246962266191126592288962311368321653801117632976361392042525716286232952150991467104997913894625235246980535305739158051471309271296 (-514555429514098006151097/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_11 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3476220284759145069687398244040819014255873439863581940605684806254164594739475939726478592444956140209808554820501240599362507142904756835405099904240757469905924660796325766268692856058153887440827865457845056030581840177037895281220762431254784 (-10289756867444286214193/2570000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_12 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3475858831492406513298896562708833243788764669833357556770708065967007412113806027522326666491615895577694232703559232248864224261251565983659544762309307585881746744633925534413014839742102401330428806093793653109414917297370122239506788539662465 (-257217176814830099195913/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_13 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3476681914523965160834673192679775379610174133402448895871124758989112669285402601919904005822874510699337443614698096938018204734923877153956913020456694336684832809110407946800423677097318297394425105435458812888131748532114387600667209215111427 (-51455616765125118411563/12850000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_14 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3475979480878551521761018526113503210427365724792849390459199749162383054099402842247277430731075737354744462898202984486669752086916049049546776175637784588650574177867489495971433970401226555897066906954105390341636087718192100983450582984220800 (-514452208628480980183779/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_15 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3476266986907106386785055070898647613705094881115959828542769366046481354768283239072595489418506829915646156704802026725061198338980789545630541028258534580086212959560594343349683598341157911567118127941835828178331725293552441127190762169536640 (-257247376870610748180951/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_16 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3474646789634573336568584305013326270348648003515736965998112344025223153745657177415813984480369146488396023153546896691024235996529720050524290174279744213525342794654530982001970499342768971698991560936435404515937885949187639930119495340388615 (-514254964262724724333779/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_17 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3475789963405842067554169896912707445071406711196351878288357173374870045710413611666622476358339271273159657638280140782021247584738750671089416449336234987120532827258618442405374228959682801072272197458771938408270067693817119799897028418990343 (-514424153127662162766727/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_18 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3475428874796142776685501636358843854796959862330958313231405543126171063634577476876756404538775396637333789956667551714706569090909439304860261620641853425031002978987718751578062241524822509339517581730787853628766466407251152894383259099197696 (-128592678552833484797151/32125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_19 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3475109044525746873471010783393124596754414042656883977515819840480964517820595479169727528464221257454008641136158060030372698619115181424217387203844131999839996523283767619442887092221761518814983390236751602482280158937340309151461330802831616 (-514323388932971870116727/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_20 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3476572178802067958547570786162554641493115018933203954941824045302428424589953063494246414961598949777360574373380663400800979866442082604987154487479576793256762602555334687695987708056646320343859406504546325554675974984632203456874933590888576 (-8039686389195120926699/2007812500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_21 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3475329688081453759800658483984005748749142627151983968055519018170208539106917751225365430856082933687256313825404558756570147132410508725847995658086835971415058385225723867163260328547081769010621385503381157544960385255957571922212884396503296 (-257178017792967164739477/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_22 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3474412575627618995265024940498438875760486352720254197562082404978590167574645221141195156940876035446751190052287258017819889131133097601068914914680488370108811146620110890859097764963088190361660539098102161897373962053312619828050969014009984 (-514220296363820626613561/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_23 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3476275217737421680805389900557619376009207208357958819619342816192438473706171640471994660920820520904698464385186191244741052232319014839024704058622553868510094470412622348291995516434546545141242962053581811266632560026756699515947274381947136 (-514495972618030857466727/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_24 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3475738182106261596387865291716108925198369907630113130456738071436824482999121230912861027476047861807073812889275848694360476594046275182811398613111117330261262144516448932287856999755870260082002231658487071727242744170609926998801085333369093 (-514416489927218989845681/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560491_25 : ReplayLeaf 142 13 := (decodeReplayLeaf 16 3474264472775800936980966158372866079780823402344241807451764734274296408966753842858488943711017127557209235158338854268407678696804479561738305815465640523491159427330330100002624974392910657271174897955304646903859294329840703568786686896431234 (-514198382192552684787929/128500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560491 : ChartTree 142 13 :=
  .split 0 true
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560491_0)
                (.split 0 true
                  (.leaf leaf_relativeHlawka320Band0BoxCap560491_1)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560491_2)))
              (.split 1 true
                (.leaf leaf_relativeHlawka320Band0BoxCap560491_3)
                (.leaf leaf_relativeHlawka320Band0BoxCap560491_4)))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560491_5)
              (.leaf leaf_relativeHlawka320Band0BoxCap560491_6)))
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560491_7)
            (.leaf leaf_relativeHlawka320Band0BoxCap560491_8)))
        (.split 1 true
          (.split 0 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560491_9)
                (.leaf leaf_relativeHlawka320Band0BoxCap560491_10))
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0BoxCap560491_11)
                (.split 0 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560491_12)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560491_13))))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560491_14)
              (.leaf leaf_relativeHlawka320Band0BoxCap560491_15)))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560491_16)
            (.leaf leaf_relativeHlawka320Band0BoxCap560491_17))))
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560491_18)
            (.leaf leaf_relativeHlawka320Band0BoxCap560491_19))
          (.leaf leaf_relativeHlawka320Band0BoxCap560491_20))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560491_21)
            (.leaf leaf_relativeHlawka320Band0BoxCap560491_22))
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560491_23)
            (.leaf leaf_relativeHlawka320Band0BoxCap560491_24)))))
    (.leaf leaf_relativeHlawka320Band0BoxCap560491_25)

private def supportIndex_relativeHlawka320Band0BoxCap560491 {n : ℕ} (start : ℕ) (h : start+n≤142)
    (j : Fin n) : Fin 142 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560491_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560491.support (supportIndex_relativeHlawka320Band0BoxCap560491 0 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560491_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560491.support (supportIndex_relativeHlawka320Band0BoxCap560491 64 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560491_through142 : ∀ j : Fin 14, ((model_relativeHlawka320Band0BoxCap560491.support (supportIndex_relativeHlawka320Band0BoxCap560491 128 (by decide) j)).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560491 : ∀ j, ((model_relativeHlawka320Band0BoxCap560491.support j).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560491 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560491_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560491 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560491_through128 a
    rwa [hEq] at hValid
  by_cases ht142 : j.val<142
  · let a : Fin 14 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560491 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560491_through142 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560491_0_valid : leaf_relativeHlawka320Band0BoxCap560491_0.Valid model_relativeHlawka320Band0BoxCap560491 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560491_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_1_valid : leaf_relativeHlawka320Band0BoxCap560491_1.Valid model_relativeHlawka320Band0BoxCap560491 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560491_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_2_valid : leaf_relativeHlawka320Band0BoxCap560491_2.Valid model_relativeHlawka320Band0BoxCap560491 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560491_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_3_valid : leaf_relativeHlawka320Band0BoxCap560491_3.Valid model_relativeHlawka320Band0BoxCap560491 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560491_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_4_valid : leaf_relativeHlawka320Band0BoxCap560491_4.Valid model_relativeHlawka320Band0BoxCap560491 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560491_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_5_valid : leaf_relativeHlawka320Band0BoxCap560491_5.Valid model_relativeHlawka320Band0BoxCap560491 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560491_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_6_valid : leaf_relativeHlawka320Band0BoxCap560491_6.Valid model_relativeHlawka320Band0BoxCap560491 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560491_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_7_valid : leaf_relativeHlawka320Band0BoxCap560491_7.Valid model_relativeHlawka320Band0BoxCap560491 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560491_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_8_valid : leaf_relativeHlawka320Band0BoxCap560491_8.Valid model_relativeHlawka320Band0BoxCap560491 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560491_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_9_valid : leaf_relativeHlawka320Band0BoxCap560491_9.Valid model_relativeHlawka320Band0BoxCap560491 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560491_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_10_valid : leaf_relativeHlawka320Band0BoxCap560491_10.Valid model_relativeHlawka320Band0BoxCap560491 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560491_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_11_valid : leaf_relativeHlawka320Band0BoxCap560491_11.Valid model_relativeHlawka320Band0BoxCap560491 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560491_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_12_valid : leaf_relativeHlawka320Band0BoxCap560491_12.Valid model_relativeHlawka320Band0BoxCap560491 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560491_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_13_valid : leaf_relativeHlawka320Band0BoxCap560491_13.Valid model_relativeHlawka320Band0BoxCap560491 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560491_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_14_valid : leaf_relativeHlawka320Band0BoxCap560491_14.Valid model_relativeHlawka320Band0BoxCap560491 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560491_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_15_valid : leaf_relativeHlawka320Band0BoxCap560491_15.Valid model_relativeHlawka320Band0BoxCap560491 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560491_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_16_valid : leaf_relativeHlawka320Band0BoxCap560491_16.Valid model_relativeHlawka320Band0BoxCap560491 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560491_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_17_valid : leaf_relativeHlawka320Band0BoxCap560491_17.Valid model_relativeHlawka320Band0BoxCap560491 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560491_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_18_valid : leaf_relativeHlawka320Band0BoxCap560491_18.Valid model_relativeHlawka320Band0BoxCap560491 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560491_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_19_valid : leaf_relativeHlawka320Band0BoxCap560491_19.Valid model_relativeHlawka320Band0BoxCap560491 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560491_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_20_valid : leaf_relativeHlawka320Band0BoxCap560491_20.Valid model_relativeHlawka320Band0BoxCap560491 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560491_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_21_valid : leaf_relativeHlawka320Band0BoxCap560491_21.Valid model_relativeHlawka320Band0BoxCap560491 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560491_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_22_valid : leaf_relativeHlawka320Band0BoxCap560491_22.Valid model_relativeHlawka320Band0BoxCap560491 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560491_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_23_valid : leaf_relativeHlawka320Band0BoxCap560491_23.Valid model_relativeHlawka320Band0BoxCap560491 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560491_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_24_valid : leaf_relativeHlawka320Band0BoxCap560491_24.Valid model_relativeHlawka320Band0BoxCap560491 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560491_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560491_25_valid : leaf_relativeHlawka320Band0BoxCap560491_25.Valid model_relativeHlawka320Band0BoxCap560491 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560491) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560491_25 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560491 : tree_relativeHlawka320Band0BoxCap560491.Valid model_relativeHlawka320Band0BoxCap560491 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560491_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560491_1_valid,leaf_relativeHlawka320Band0BoxCap560491_2_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560491_3_valid,leaf_relativeHlawka320Band0BoxCap560491_4_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560491_5_valid,leaf_relativeHlawka320Band0BoxCap560491_6_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560491_7_valid,leaf_relativeHlawka320Band0BoxCap560491_8_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560491_9_valid,leaf_relativeHlawka320Band0BoxCap560491_10_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560491_11_valid,⟨leaf_relativeHlawka320Band0BoxCap560491_12_valid,leaf_relativeHlawka320Band0BoxCap560491_13_valid⟩⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560491_14_valid,leaf_relativeHlawka320Band0BoxCap560491_15_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560491_16_valid,leaf_relativeHlawka320Band0BoxCap560491_17_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560491_18_valid,leaf_relativeHlawka320Band0BoxCap560491_19_valid⟩,leaf_relativeHlawka320Band0BoxCap560491_20_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560491_21_valid,leaf_relativeHlawka320Band0BoxCap560491_22_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560491_23_valid,leaf_relativeHlawka320Band0BoxCap560491_24_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560491_25_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560491 (p : ℝ) (hpa : (257/80 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560491.orders model_relativeHlawka320Band0BoxCap560491.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560491,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560491.orders model_relativeHlawka320Band0BoxCap560491.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560491.orders model_relativeHlawka320Band0BoxCap560491.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560491.caps j).Valid (257/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560490_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560491_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560491_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560491_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560491_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560491_12_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560491.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560491.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560491,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560491.signs i (model_relativeHlawka320Band0BoxCap560491.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560491 p (257/80 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridRelative129d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative129d40n128,support_relativeHlawka320Band0BoxCap560491,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560491 valid_relativeHlawka320Band0BoxCap560491
private def model_relativeHlawka320Band0BoxCap560492 : ChartReplay 128 40 7 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative129d40n128 (by decide) (129/89:ℚ) 1961269144245413520370145638919473751671343418103351842015595690104784903602703109802878524582230301870978644755778614128992106336662114945970867865063601689000076189046776915400070990135254597601627807302380618935040367849223418600547566282019778801650461694890414356896875054257269404781086632405660323595639944528191740745138390147762539593000012126355910271055303070635728133286323414274827154120569038609841449276630892239258918489436119423477206162430841365652790330676755067475338875198623409187578820675301849446764143891362295547251230942579737836718999936555868590953502984310003459669539178009037621945139925086206032733524853922662747013845532629561071432645447697856582310219953234356071682007449817268939465331775109979602899482909640580379768380168563969156462757142415999030980609313169602406479325910684315314109236078133215534141695047558593856782080191772588086925679838662963587723156257118415916318607965219190063704807715271554721228374014396636168248995577208102103014251340146273487721666987561969604235116782716 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560490_1,cap_relativeHlawka320Band0BoxCap560490_4,cap_relativeHlawka320Band0BoxCap560490_5,cap_relativeHlawka320Band0BoxCap560490_7,cap_relativeHlawka320Band0BoxCap560491_12,cap_relativeHlawka320Band0BoxCap560490_2,cap_relativeHlawka320Band0BoxCap560490_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560492_0 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 3476501200914060971263100288738996537588024504687400486456917320753073474653341345491869519255307948775735934396621715323033855640892762361751687499882259408602516864150665021749483989630122273427777403219161021693971824935086901480518364028215425 (-20581177267956002930193/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560492_1 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 3463665846163258157650160430659479251201249263397307940258686374502153627141835786133262860244150273286118913377611039031915455242911405125313943677903576361002430223068529617313538967874596130222739465913699758912329429138485694636446157858451585 (-512629762091905163984607/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560492_2 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 3475580728406078636947325928295761287583952868928759832250214041814838371292355646957267592032854985990048774601228858645590319902692118639645409649070933621893858305539279194040662052159302028831856553681328467033068318817494975891280873399480449 (-102878640709147692864327/25700000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560492_3 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 3474344254526612894898199882904748062501081268315751189321541314005673035437295248214389195296223819968354419557768015683083100321918973011477452928927990809052381808694116097367396619281295052174579466157165794345460478333809503728596206123458688 (-10284203741151564017193/2570000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560492_4 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 3475068333172002283353642465498095013106752881449836359418950697560913462802416226818360081583278403721229744910828615318835833533074596575008369365253527307798989413179799489937961313909257221001235812144498162420610541230966593363667564402176262 (-257158676061916745280951/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560492_5 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 3470750898014438209441097264446605599021460769753458894491994855706684890044275239487549774480798795021773361974981831124883194551953484219593122305258417500860342455360416695522416807978381706401126514435736555796648011783168944775871430597931266 (-256839184494860846664891/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560492_6 : ReplayLeaf 40 7 := (decodeReplayLeaf 16 3476337235481034370254099729761841532377510214120070967691297964060409840340801626400109872538922568015444430116888059956290454926255158667772150881911447536240507460191411201625758648553327715660340247391056898759306648149186293334664730196439298 (-257252579632166186214891/64250000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560492 : ChartTree 40 7 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.leaf leaf_relativeHlawka320Band0BoxCap560492_0)
        (.leaf leaf_relativeHlawka320Band0BoxCap560492_1))
      (.leaf leaf_relativeHlawka320Band0BoxCap560492_2))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560492_3)
          (.leaf leaf_relativeHlawka320Band0BoxCap560492_4))
        (.leaf leaf_relativeHlawka320Band0BoxCap560492_5))
      (.leaf leaf_relativeHlawka320Band0BoxCap560492_6))

private theorem support_relativeHlawka320Band0BoxCap560492 : ∀ j, ((model_relativeHlawka320Band0BoxCap560492.support j).witness).Valid supportGridRelative129d40n128 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band0BoxCap560492_0_valid : leaf_relativeHlawka320Band0BoxCap560492_0.Valid model_relativeHlawka320Band0BoxCap560492 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560492) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560492_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560492_1_valid : leaf_relativeHlawka320Band0BoxCap560492_1.Valid model_relativeHlawka320Band0BoxCap560492 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560492) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560492_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560492_2_valid : leaf_relativeHlawka320Band0BoxCap560492_2.Valid model_relativeHlawka320Band0BoxCap560492 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560492) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560492_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560492_3_valid : leaf_relativeHlawka320Band0BoxCap560492_3.Valid model_relativeHlawka320Band0BoxCap560492 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560492) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560492_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560492_4_valid : leaf_relativeHlawka320Band0BoxCap560492_4.Valid model_relativeHlawka320Band0BoxCap560492 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560492) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560492_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560492_5_valid : leaf_relativeHlawka320Band0BoxCap560492_5.Valid model_relativeHlawka320Band0BoxCap560492 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560492) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560492_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560492_6_valid : leaf_relativeHlawka320Band0BoxCap560492_6.Valid model_relativeHlawka320Band0BoxCap560492 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560492) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560492_6 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560492 : tree_relativeHlawka320Band0BoxCap560492.Valid model_relativeHlawka320Band0BoxCap560492 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560492_0_valid,leaf_relativeHlawka320Band0BoxCap560492_1_valid⟩,leaf_relativeHlawka320Band0BoxCap560492_2_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560492_3_valid,leaf_relativeHlawka320Band0BoxCap560492_4_valid⟩,leaf_relativeHlawka320Band0BoxCap560492_5_valid⟩,leaf_relativeHlawka320Band0BoxCap560492_6_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560492 (p : ℝ) (hpa : (257/80 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560492.orders model_relativeHlawka320Band0BoxCap560492.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560492,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560492.orders model_relativeHlawka320Band0BoxCap560492.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560492.orders model_relativeHlawka320Band0BoxCap560492.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560492.caps j).Valid (257/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560490_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560491_12_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560490_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560492.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560492.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560492,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560492.signs i (model_relativeHlawka320Band0BoxCap560492.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560492 p (257/80 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridRelative129d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative129d40n128,support_relativeHlawka320Band0BoxCap560492,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560492 valid_relativeHlawka320Band0BoxCap560492
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (257/80 : ℝ)≤p) (hb : p≤(129/40 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560490 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560491 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560492 p ha hb X h he ht

#print axioms solution
