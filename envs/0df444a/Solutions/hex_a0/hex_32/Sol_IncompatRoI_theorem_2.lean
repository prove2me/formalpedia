-- Prove2me | solution 1 for IncompatRoI.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:42:58.745123+00:00
-- url     : https://prove2.me/submissions/2b60d846-dfbb-425e-84e1-c8cb720ead41

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix ComplexOrder

open IncompatRoI

namespace MUR

variable {A : Type} [Fintype A] [DecidableEq A]

lemma real_smul_one_herm (c : ℝ) : ((c : ℂ) • (1 : Matrix A A ℂ)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

lemma real_smul_one_psd (c : ℝ) (hc : 0 ≤ c) : ((c : ℂ) • (1 : Matrix A A ℂ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hc)

/-- For Hermitian `D` and `c ≥ ‖D‖`, `c·1 + D ⪰ 0`. -/
lemma add_psd (D : Matrix A A ℂ) (hD : D.IsHermitian) (c : ℝ) (hc : opNorm D ≤ c) :
    ((c : ℂ) • (1 : Matrix A A ℂ) + D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((real_smul_one_herm c).add hD) ?_
  intro x
  have e1 : star x ⬝ᵥ (((c : ℂ) • (1 : Matrix A A ℂ) + D) *ᵥ x) =
      (c : ℂ) * (star x ⬝ᵥ x) + star x ⬝ᵥ (D *ᵥ x) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
  rw [e1]
  set u : EuclideanSpace ℂ A := WithLp.toLp 2 x with hu
  have h1 : star x ⬝ᵥ x = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have h := EuclideanSpace.inner_toLp_toLp x x
    rw [inner_self_eq_norm_sq_to_K] at h
    rw [dotProduct_comm, ← h, hu]
    push_cast
    rfl
  have h2 : star x ⬝ᵥ (D *ᵥ x) = inner ℂ u (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A) D u) := by
    rw [hu, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have him : (star x ⬝ᵥ (D *ᵥ x)).im = 0 := hD.im_star_dotProduct_mulVec_self x
  have hc' : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A) D‖ ≤ c := hc
  have hb : ‖star x ⬝ᵥ (D *ᵥ x)‖ ≤ c * ‖u‖ ^ 2 := by
    rw [h2]
    calc ‖inner ℂ u (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A) D u)‖
        ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A) D u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A) D‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖u‖ * (c * ‖u‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc' (norm_nonneg _)) (norm_nonneg _)
      _ = c * ‖u‖ ^ 2 := by ring
  have hre := Complex.abs_re_le_norm (star x ⬝ᵥ (D *ᵥ x))
  have hre' := neg_abs_le (star x ⬝ᵥ (D *ᵥ x)).re
  rw [h1, Complex.nonneg_iff]
  constructor
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    linarith
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      zero_mul, add_zero, him]

lemma opNorm_neg (D : Matrix A A ℂ) : opNorm (-D) = opNorm D := by
  unfold opNorm
  rw [map_neg, norm_neg]

lemma sub_psd (D : Matrix A A ℂ) (hD : D.IsHermitian) (c : ℝ) (hc : opNorm D ≤ c) :
    ((c : ℂ) • (1 : Matrix A A ℂ) - D).PosSemidef := by
  rw [sub_eq_add_neg]
  exact add_psd (-D) hD.neg c (by rw [opNorm_neg]; exact hc)

lemma opNorm_nonneg (D : Matrix A A ℂ) : 0 ≤ opNorm D := norm_nonneg _

lemma eq_of_opNorm_zero (D : Matrix A A ℂ) (h : opNorm D = 0) : D = 0 := by
  unfold opNorm at h
  rw [norm_eq_zero] at h
  have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A) D = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A) 0 := by
    rw [h, map_zero]
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A)).injective h2


section Main

variable {X Y : Type} [Fintype X] [Fintype Y]

def G1 (G : X × Y → Matrix A A ℂ) : X → Matrix A A ℂ := fun x => ∑ y, G (x, y)
def G2 (G : X × Y → Matrix A A ℂ) : Y → Matrix A A ℂ := fun y => ∑ x, G (x, y)

lemma sumD (E : X → Matrix A A ℂ) (hE : IsPOVM E) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) :
    ∑ x, (E x - G1 G x) = 0 := by
  rw [Finset.sum_sub_distrib, hE.2]
  unfold G1
  rw [← Fintype.sum_prod_type, hG.2, sub_self]

lemma sumD' (F : Y → Matrix A A ℂ) (hF : IsPOVM F) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) :
    ∑ y, (F y - G2 G y) = 0 := by
  rw [Finset.sum_sub_distrib, hF.2]
  unfold G2
  rw [Finset.sum_comm, ← Fintype.sum_prod_type, hG.2, sub_self]

/-- `P^x = (‖D^x‖ 1 + D^x)/2`. -/
noncomputable def Pm (E : X → Matrix A A ℂ) (G : X × Y → Matrix A A ℂ) (x : X) : Matrix A A ℂ :=
  (((1 / 2 : ℝ)) : ℂ) • (((opNorm (E x - G1 G x) : ℝ) : ℂ) • 1 + (E x - G1 G x))

noncomputable def Qm (F : Y → Matrix A A ℂ) (G : X × Y → Matrix A A ℂ) (y : Y) : Matrix A A ℂ :=
  (((1 / 2 : ℝ)) : ℂ) • (((opNorm (F y - G2 G y) : ℝ) : ℂ) • 1 + (F y - G2 G y))

lemma sum_Pm (E : X → Matrix A A ℂ) (hE : IsPOVM E) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) :
    ∑ x, Pm E G x = (((povmError E (G1 G) / 2 : ℝ)) : ℂ) • 1 := by
  unfold Pm
  rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_smul, sumD E hE G hG, add_zero,
    smul_smul]
  unfold povmError G1
  congr 1
  push_cast
  ring

lemma sum_Qm (F : Y → Matrix A A ℂ) (hF : IsPOVM F) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) :
    ∑ y, Qm F G y = (((povmError F (G2 G) / 2 : ℝ)) : ℂ) • 1 := by
  unfold Qm
  rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_smul, sumD' F hF G hG, add_zero,
    smul_smul]
  unfold povmError G2
  congr 1
  push_cast
  ring

lemma herm_of_povm {Z : Type} [Fintype Z] (E : Z → Matrix A A ℂ) (hE : IsPOVM E) (z : Z) :
    (E z).IsHermitian := (hE.1 z).1

lemma herm_G1 (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) (x : X) : (G1 G x).IsHermitian := by
  unfold G1 Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun y _ => (hG.1 (x, y)).1

lemma herm_G2 (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) (y : Y) : (G2 G y).IsHermitian := by
  unfold G2 Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ => (hG.1 (x, y)).1

lemma half_nonneg_c : (0 : ℂ) ≤ (((1 / 2 : ℝ)) : ℂ) := Complex.zero_le_real.mpr (by norm_num)

lemma Pm_psd (E : X → Matrix A A ℂ) (hE : IsPOVM E) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G)
    (x : X) : (Pm E G x).PosSemidef :=
  (add_psd _ ((herm_of_povm E hE x).sub (herm_G1 G hG x)) _ le_rfl).smul half_nonneg_c

lemma Qm_psd (F : Y → Matrix A A ℂ) (hF : IsPOVM F) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G)
    (y : Y) : (Qm F G y).PosSemidef :=
  (add_psd _ ((herm_of_povm F hF y).sub (herm_G2 G hG y)) _ le_rfl).smul half_nonneg_c

lemma Pm_sub_psd (E : X → Matrix A A ℂ) (hE : IsPOVM E) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G)
    (x : X) : (Pm E G x - (E x - G1 G x)).PosSemidef := by
  have h : Pm E G x - (E x - G1 G x) =
      (((1 / 2 : ℝ)) : ℂ) • (((opNorm (E x - G1 G x) : ℝ) : ℂ) • 1 - (E x - G1 G x)) := by
    unfold Pm
    push_cast
    module
  rw [h]
  exact (sub_psd _ ((herm_of_povm E hE x).sub (herm_G1 G hG x)) _ le_rfl).smul half_nonneg_c

lemma Qm_sub_psd (F : Y → Matrix A A ℂ) (hF : IsPOVM F) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G)
    (y : Y) : (Qm F G y - (F y - G2 G y)).PosSemidef := by
  have h : Qm F G y - (F y - G2 G y) =
      (((1 / 2 : ℝ)) : ℂ) • (((opNorm (F y - G2 G y) : ℝ) : ℂ) • 1 - (F y - G2 G y)) := by
    unfold Qm
    push_cast
    module
  rw [h]
  exact (sub_psd _ ((herm_of_povm F hF y).sub (herm_G2 G hG y)) _ le_rfl).smul half_nonneg_c


lemma card_ne_zero_of_povm {Z : Type} [Fintype Z] [Nonempty A] (E : Z → Matrix A A ℂ)
    (hE : IsPOVM E) : (Fintype.card Z : ℝ) ≠ 0 := by
  intro h
  have h0 : Fintype.card Z = 0 := by exact_mod_cast h
  have hZ : IsEmpty Z := Fintype.card_eq_zero_iff.mp h0
  have h1 : (1 : Matrix A A ℂ) = 0 := by rw [← hE.2]; exact Finset.sum_of_isEmpty _
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have := congrFun (congrFun h1 a) a
  simp at this

lemma sum_inv_card {Z : Type} [Fintype Z] (h : (Fintype.card Z : ℝ) ≠ 0) :
    ∑ _z : Z, ((((Fintype.card Z : ℝ)⁻¹ : ℝ)) : ℂ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  have h' : (Fintype.card Z : ℂ) ≠ 0 := by exact_mod_cast h
  field_simp

/-- The noise operators `ν^{xy} = q P^x + p Q^y`. -/
noncomputable def nu (E : X → Matrix A A ℂ) (F : Y → Matrix A A ℂ) (G : X × Y → Matrix A A ℂ)
    (z : X × Y) : Matrix A A ℂ :=
  ((((Fintype.card Y : ℝ)⁻¹ : ℝ)) : ℂ) • Pm E G z.1 + ((((Fintype.card X : ℝ)⁻¹ : ℝ)) : ℂ) • Qm F G z.2

lemma sum_nu_y [Nonempty A] (E : X → Matrix A A ℂ) (F : Y → Matrix A A ℂ) (hF : IsPOVM F)
    (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) (x : X) :
    ∑ y, nu E F G (x, y) = Pm E G x +
      (((((Fintype.card X : ℝ)⁻¹ * (povmError F (G2 G) / 2)) : ℝ)) : ℂ) • 1 := by
  unfold nu
  dsimp only
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, sum_inv_card (card_ne_zero_of_povm F hF), one_smul,
    ← Finset.smul_sum, sum_Qm F hF G hG, smul_smul]
  push_cast
  rfl

lemma sum_nu_x [Nonempty A] (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ)
    (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) (y : Y) :
    ∑ x, nu E F G (x, y) =
      (((((Fintype.card Y : ℝ)⁻¹ * (povmError E (G1 G) / 2)) : ℝ)) : ℂ) • 1 + Qm F G y := by
  unfold nu
  dsimp only
  rw [Finset.sum_add_distrib, ← Finset.sum_smul,
    sum_inv_card (card_ne_zero_of_povm E hE), one_smul,
    ← Finset.smul_sum, sum_Pm E hE G hG, smul_smul]
  push_cast
  rfl

lemma nu_psd (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ) (hF : IsPOVM F)
    (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) (z : X × Y) : (nu E F G z).PosSemidef := by
  unfold nu
  refine Matrix.PosSemidef.add ?_ ?_
  · exact (Pm_psd E hE G hG z.1).smul (Complex.zero_le_real.mpr (by positivity))
  · exact (Qm_psd F hF G hG z.2).smul (Complex.zero_le_real.mpr (by positivity))


noncomputable def rr (E : X → Matrix A A ℂ) (F : Y → Matrix A A ℂ) (G : X × Y → Matrix A A ℂ) : ℝ :=
  (povmError E (G1 G) + povmError F (G2 G)) / 2

lemma povmError_nonneg {Z : Type} [Fintype Z] (E G : Z → Matrix A A ℂ) : 0 ≤ povmError E G :=
  Finset.sum_nonneg fun z _ => opNorm_nonneg _

lemma rr_nonneg (E : X → Matrix A A ℂ) (F : Y → Matrix A A ℂ) (G : X × Y → Matrix A A ℂ) :
    0 ≤ rr E F G := by
  unfold rr
  have := povmError_nonneg E (G1 G)
  have := povmError_nonneg F (G2 G)
  linarith

noncomputable def Jm (E : X → Matrix A A ℂ) (F : Y → Matrix A A ℂ) (G : X × Y → Matrix A A ℂ)
    (z : X × Y) : Matrix A A ℂ :=
  ((1 + ((rr E F G : ℝ) : ℂ))⁻¹) • (G z + nu E F G z)

noncomputable def Mm (E : X → Matrix A A ℂ) (F : Y → Matrix A A ℂ) (G : X × Y → Matrix A A ℂ)
    (x : X) : Matrix A A ℂ :=
  (((rr E F G : ℝ) : ℂ)⁻¹) • (Pm E G x - (E x - G1 G x) +
    (((((Fintype.card X : ℝ)⁻¹ * (povmError F (G2 G) / 2)) : ℝ)) : ℂ) • 1)

noncomputable def Nm (E : X → Matrix A A ℂ) (F : Y → Matrix A A ℂ) (G : X × Y → Matrix A A ℂ)
    (y : Y) : Matrix A A ℂ :=
  (((rr E F G : ℝ) : ℂ)⁻¹) • (Qm F G y - (F y - G2 G y) +
    (((((Fintype.card Y : ℝ)⁻¹ * (povmError E (G1 G) / 2)) : ℝ)) : ℂ) • 1)

lemma inv_nonneg_c (r : ℝ) (hr : 0 ≤ r) : (0 : ℂ) ≤ ((r : ℂ))⁻¹ := by
  rw [← Complex.ofReal_inv]
  exact Complex.zero_le_real.mpr (inv_nonneg.mpr hr)

lemma Mm_povm [Nonempty A] (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ)
    (hF : IsPOVM F) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) (hr : rr E F G ≠ 0) :
    IsPOVM (Mm E F G) := by
  have hX := card_ne_zero_of_povm E hE
  refine ⟨fun x => ?_, ?_⟩
  · unfold Mm
    refine Matrix.PosSemidef.smul ?_ (inv_nonneg_c _ (rr_nonneg E F G))
    refine (Pm_sub_psd E hE G hG x).add (real_smul_one_psd _ ?_)
    have := povmError_nonneg F (G2 G)
    positivity
  · unfold Mm
    rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_Pm E hE G hG,
      sumD E hE G hG, sub_zero, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, ← add_smul, smul_smul]
    convert one_smul ℂ (1 : Matrix A A ℂ) using 2
    have hr' : ((rr E F G : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr
    have hX' : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast hX
    unfold rr at hr' ⊢
    push_cast at hr' ⊢
    have hs : ((povmError E (G1 G) : ℝ) : ℂ) + ((povmError F (G2 G) : ℝ) : ℂ) ≠ 0 := by
      intro h; apply hr'; rw [h, zero_div]
    field_simp

lemma Nm_povm [Nonempty A] (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ)
    (hF : IsPOVM F) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) (hr : rr E F G ≠ 0) :
    IsPOVM (Nm E F G) := by
  have hY := card_ne_zero_of_povm F hF
  refine ⟨fun y => ?_, ?_⟩
  · unfold Nm
    refine Matrix.PosSemidef.smul ?_ (inv_nonneg_c _ (rr_nonneg E F G))
    refine (Qm_sub_psd F hF G hG y).add (real_smul_one_psd _ ?_)
    have := povmError_nonneg E (G1 G)
    positivity
  · unfold Nm
    rw [← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_Qm F hF G hG,
      sumD' F hF G hG, sub_zero, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, ← add_smul, smul_smul]
    convert one_smul ℂ (1 : Matrix A A ℂ) using 2
    have hr' : ((rr E F G : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr
    have hY' : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast hY
    unfold rr at hr' ⊢
    push_cast at hr' ⊢
    have hs : ((povmError E (G1 G) : ℝ) : ℂ) + ((povmError F (G2 G) : ℝ) : ℂ) ≠ 0 := by
      intro h; apply hr'; rw [h, zero_div]
    field_simp
    ring


lemma Jm_povm [Nonempty A] (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ)
    (hF : IsPOVM F) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) : IsPOVM (Jm E F G) := by
  have hX := card_ne_zero_of_povm E hE
  have hr0 := rr_nonneg E F G
  have h1r : (1 + ((rr E F G : ℝ) : ℂ))⁻¹ = (((1 + rr E F G)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  refine ⟨fun z => ?_, ?_⟩
  · unfold Jm
    rw [h1r]
    exact ((hG.1 z).add (nu_psd E hE F hF G hG z)).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr (by linarith)))
  · unfold Jm
    rw [← Finset.smul_sum, Finset.sum_add_distrib, hG.2, Fintype.sum_prod_type]
    simp only [sum_nu_y E F hF G hG]
    rw [Finset.sum_add_distrib, sum_Pm E hE G hG, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have e : (1 : Matrix A A ℂ) + ((((povmError E (G1 G) / 2 : ℝ)) : ℂ) • (1 : Matrix A A ℂ) +
        ((Fintype.card X : ℂ) * ((((Fintype.card X : ℝ)⁻¹ * (povmError F (G2 G) / 2)) : ℝ) : ℂ)) •
          (1 : Matrix A A ℂ)) = (1 + ((rr E F G : ℝ) : ℂ)) • (1 : Matrix A A ℂ) := by
      rw [← add_smul, add_smul (1 : ℂ), one_smul]
      congr 2
      have hX' : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast hX
      unfold rr
      push_cast
      field_simp
    rw [e, smul_smul, inv_mul_cancel₀, one_smul]
    have : (0 : ℝ) < 1 + rr E F G := by linarith
    exact_mod_cast this.ne'

lemma marg_x [Nonempty A] (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ)
    (hF : IsPOVM F) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) (hr : rr E F G ≠ 0) (x : X) :
    ∑ y, Jm E F G (x, y) =
      ((1 + ((rr E F G : ℝ) : ℂ))⁻¹) • (E x + ((rr E F G : ℝ) : ℂ) • Mm E F G x) := by
  unfold Jm Mm
  rw [← Finset.smul_sum, Finset.sum_add_distrib, sum_nu_y E F hF G hG, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast hr), one_smul]
  congr 1
  unfold G1
  abel

lemma marg_y [Nonempty A] (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ)
    (hF : IsPOVM F) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) (hr : rr E F G ≠ 0) (y : Y) :
    ∑ x, Jm E F G (x, y) =
      ((1 + ((rr E F G : ℝ) : ℂ))⁻¹) • (F y + ((rr E F G : ℝ) : ℂ) • Nm E F G y) := by
  unfold Jm Nm
  rw [← Finset.smul_sum, Finset.sum_add_distrib, sum_nu_x E hE F G hG, smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast hr), one_smul]
  congr 1
  unfold G2
  abel

lemma feasible [Nonempty A] (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ)
    (hF : IsPOVM F) (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) :
    rr E F G ∈ {r : ℝ | 0 ≤ r ∧ ∃ (M : X → Matrix A A ℂ) (N : Y → Matrix A A ℂ),
      IsPOVM M ∧ IsPOVM N ∧
        JointlyMeasurable (fun x => ((1 + (r : ℂ))⁻¹) • (E x + (r : ℂ) • M x))
          (fun y => ((1 + (r : ℂ))⁻¹) • (F y + (r : ℂ) • N y))} := by
  refine ⟨rr_nonneg E F G, ?_⟩
  by_cases hr : rr E F G = 0
  · -- exact joint measurability: the errors vanish
    have he1 : povmError E (G1 G) = 0 := by
      have := povmError_nonneg E (G1 G); have := povmError_nonneg F (G2 G)
      unfold rr at hr; linarith
    have he2 : povmError F (G2 G) = 0 := by
      have := povmError_nonneg E (G1 G); have := povmError_nonneg F (G2 G)
      unfold rr at hr; linarith
    have hEx : ∀ x, E x = G1 G x := by
      intro x
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => opNorm_nonneg (E x - G1 G x))).mp he1
        x (Finset.mem_univ x)
      exact sub_eq_zero.mp (eq_of_opNorm_zero _ h0)
    have hFy : ∀ y, F y = G2 G y := by
      intro y
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => opNorm_nonneg (F y - G2 G y))).mp he2
        y (Finset.mem_univ y)
      exact sub_eq_zero.mp (eq_of_opNorm_zero _ h0)
    refine ⟨E, F, hE, hF, G, hG, fun x => ?_, fun y => ?_⟩
    · rw [hr]; simp only [Complex.ofReal_zero, add_zero, inv_one, zero_smul, one_smul]
      exact (hEx x).symm
    · rw [hr]; simp only [Complex.ofReal_zero, add_zero, inv_one, zero_smul, one_smul]
      exact (hFy y).symm
  · exact ⟨Mm E F G, Nm E F G, Mm_povm E hE F hF G hG hr, Nm_povm E hE F hF G hG hr,
      Jm E F G, Jm_povm E hE F hF G hG, marg_x E hE F hF G hG hr, marg_y E hE F hF G hG hr⟩

end Main

end MUR

open MUR in
/-- arXiv:2605.11924v3, **Theorem 2**, p. 7. -/
theorem solution {A X Y : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype X] [Fintype Y]
    (E : X → Matrix A A ℂ) (hE : IsPOVM E) (F : Y → Matrix A A ℂ) (hF : IsPOVM F)
    (G : X × Y → Matrix A A ℂ) (hG : IsPOVM G) :
    2 * RoIPOVM E F ≤
      povmError E (fun x => ∑ y, G (x, y)) + povmError F (fun y => ∑ x, G (x, y)) := by
  have hle : RoIPOVM E F ≤ rr E F G := csInf_le ⟨0, fun t ht => ht.1⟩ (feasible E hE F hF G hG)
  have h : rr E F G = (povmError E (fun x => ∑ y, G (x, y)) +
      povmError F (fun y => ∑ x, G (x, y))) / 2 := rfl
  rw [h] at hle
  linarith
