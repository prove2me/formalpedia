-- Prove2me | solution 1 for XYSort.projection_update_stability
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T21:10:29.161868+00:00
-- url     : https://prove2.me/submissions/a05b65e9-8571-4a3b-8bcb-82c2259de3ba

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

open Matrix
open scoped Matrix.Norms.L2Operator


/-! Appendix A.3. Exact update of an orthogonal projection when the rows
are rescaled. Symmetric D suffices for the algebraic identities. -/
namespace XYSort.Projection
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def aux (P D : Matrix ι ι ℝ) := 1 - P + P * D^2 * P

noncomputable def update (P D : Matrix ι ι ℝ) := D * P * (aux P D)⁻¹ * P * D

variable {P D : Matrix ι ι ℝ}

theorem aux_symm (hP : Pᵀ = P) (hD : Dᵀ = D) :
    (aux P D)ᵀ = aux P D := by
  simp only [aux,transpose_add,transpose_sub,transpose_one,transpose_mul,transpose_pow,hP,hD,
    Matrix.mul_assoc]

theorem update_symm (hP : Pᵀ = P) (hD : Dᵀ = D) :
    (update P D)ᵀ = update P D := by
  simp only [update,transpose_mul,transpose_nonsing_inv,aux_symm hP hD,hP,hD,Matrix.mul_assoc]

/-- On the original subspace A acts by the compressed square D². -/
theorem aux_mul (D : Matrix ι ι ℝ) (hPP : P*P = P) : aux P D * P = P * D^2 * P := by
  rw [aux,add_mul,sub_mul,Matrix.one_mul,hPP,sub_self,zero_add,Matrix.mul_assoc,hPP]

theorem aux_orthogonal (D : Matrix ι ι ℝ) {x : ι → ℝ} (hx : P *ᵥ x = 0) :
    aux P D *ᵥ x = x := by
  rw [aux,add_mulVec,sub_mulVec,one_mulVec,hx,sub_zero,← mulVec_mulVec,hx,mulVec_zero,add_zero]

/-- Q fixes the rescaled column space. -/
theorem update_mul (hPP : P*P = P) (hA : IsUnit (aux P D)) :
    update P D * (D*P) = D*P := by
  have e : P * (D * (D * P)) = aux P D * P := by
    rw [aux_mul D hPP,pow_two]
    simp only [Matrix.mul_assoc]
  simp only [update,Matrix.mul_assoc]
  rw [e,nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hA),hPP]

theorem update_fixes (hPP : P*P = P) (hA : IsUnit (aux P D))
    {x : ι → ℝ} (hx : P *ᵥ x = x) :
    update P D *ᵥ D *ᵥ x = D *ᵥ x := by
  have he : (D*P) *ᵥ x = D *ᵥ x := by rw [← mulVec_mulVec,hx]
  rw [← he,mulVec_mulVec,update_mul hPP hA]

theorem update_idem (hPP : P*P = P) (hA : IsUnit (aux P D)) :
    update P D * update P D = update P D := by
  conv_lhs => arg 2; unfold update
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,update_mul hPP hA]
  rfl

/-- Equality of the image with DE, where E is the original image. -/
theorem update_range (hPP : P*P = P) (hA : IsUnit (aux P D)) :
    Set.range (update P D).mulVec = D.mulVec '' Set.range P.mulVec := by
  ext x
  constructor
  · rintro ⟨b,rfl⟩
    let y := (aux P D)⁻¹ *ᵥ P *ᵥ D *ᵥ b
    refine ⟨P *ᵥ y, ⟨y,rfl⟩,?_⟩
    simp only [y,update,mulVec_mulVec,Matrix.mul_assoc]
  · rintro ⟨z,⟨x,rfl⟩,rfl⟩
    exact ⟨D *ᵥ P *ᵥ x,update_fixes hPP hA (by rw [mulVec_mulVec,hPP])⟩

/-- Orthogonality of the residual to every rescaled vector. -/
theorem update_orthogonal (hP : Pᵀ = P) (hD : Dᵀ = D)
    (hPP : P*P = P) (hA : IsUnit (aux P D)) (x y : ι → ℝ) :
    (x - update P D *ᵥ x) ⬝ᵥ (D *ᵥ P *ᵥ y) = 0 := by
  have ht := congrArg Matrix.transpose (update_mul hPP hA)
  rw [transpose_mul,update_symm hP hD] at ht
  rw [mulVec_mulVec y,dotProduct_mulVec,← mulVec_transpose,mulVec_sub,
    mulVec_mulVec x,ht,sub_self,zero_dotProduct]

/-- The diagonal case of the update in Appendix A.3. -/
theorem diagonal_update (hP : Pᵀ = P) (hPP : P*P = P) (d : ι → ℝ)
    (hA : IsUnit (aux P (diagonal d))) :
    let Q := update P (diagonal d)
    Qᵀ = Q ∧ Q*Q = Q ∧ Set.range Q.mulVec = (diagonal d).mulVec '' Set.range P.mulVec :=
  ⟨update_symm hP (by simp),update_idem hPP hA,update_range hPP hA⟩

end XYSort.Projection


/-! Appendix A.3. Euclidean operator norm bounds for the projection update. -/
namespace XYSort.Projection
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P D : Matrix ι ι ℝ} {d : ι → ℝ} {s : ℝ}
local notation "L₂" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)

theorem norm_projection_le (hP : Pᵀ = P) (hPP : P * P = P) : ‖P‖ ≤ 1 := by
  have eq := l2_opNorm_conjTranspose_mul_self P
  rw [conjTranspose_eq_transpose_of_trivial, hP, hPP] at eq
  nlinarith [sq_nonneg (‖P‖ - 1)]

theorem norm_diagonal_le (hs : 1 ≤ s) (lower : ∀ i, 1 / s ≤ d i)
    (upper : ∀ i, d i ≤ s) : ‖diagonal d‖ ≤ s := by
  have sp : 0 < s := zero_lt_one.trans_le hs
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg sp.le]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg ((one_div_pos.mpr sp).le.trans (lower i))]
  exact upper i

private theorem apply_norm_le (h : ‖D‖ ≤ s) (x : EuclideanSpace ℝ ι) :
    ‖L₂ D x‖ ≤ s * ‖x‖ := by
  refine ((L₂ D).le_opNorm x).trans ?_
  rw [l2_opNorm_toEuclideanCLM]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg x)

theorem diagonal_lower (hs : 1 ≤ s) (lower : ∀ i, 1 / s ≤ d i)
    (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ s * ‖L₂ (diagonal d) x‖ := by
  have sp : 0 < s := zero_lt_one.trans_le hs
  have dp (i) : 0 < d i := (one_div_pos.mpr sp).trans_le (lower i)
  let E := diagonal (fun i => 1 / d i)
  have hE : ‖E‖ ≤ s := by
    dsimp only [E]
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg sp.le]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (dp i))]
    exact (one_div_le sp (dp i)).mp (lower i)
  have hED : E * diagonal d = 1 := by
    simp [E,diagonal_mul_diagonal,(dp _).ne']
  have h := apply_norm_le hE (L₂ (diagonal d) x)
  rwa [← mul_apply_eq_comp, ← map_mul, hED, map_one,
       one_apply_eq_self] at h

private theorem move_factor (hP : Pᵀ = P) (x y : EuclideanSpace ℝ ι) :
    ⟪x, L₂ P y⟫ = ⟪L₂ P x, y⟫ := by
  have h := ContinuousLinearMap.adjoint_inner_right (L₂ P) x y
  rwa [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hP] at h

theorem aux_inner (hP : Pᵀ = P) (hPP : P * P = P) (hD : Dᵀ = D)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, L₂ (aux P D) x⟫ =
      ‖x‖ ^ 2 - ‖L₂ P x‖ ^ 2 +
        ‖L₂ D (L₂ P x)‖ ^ 2 := by
  have h : ⟪x, L₂ P x⟫ = ‖L₂ P x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← move_factor hP, ← mul_apply_eq_comp,
      ← map_mul, hPP]
  simp only [aux, sq, map_add, map_sub, map_one, map_mul, _root_.add_apply,
    _root_.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    inner_add_right, inner_sub_right]
  rw [h,move_factor hP,move_factor hD,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, sq, sq, sq]

private theorem scalar_lower {a b c : ℝ} (hs : 1 ≤ s)
    (hb : 0 ≤ b) (ha : b ≤ a) (hc : b ≤ s * c) :
    a ^ 2 ≤ s ^ 2 * (a ^ 2 - b ^ 2 + c ^ 2) := by
  have h₁ := (sq_le_sq₀ hb (hb.trans ha)).mpr ha
  have h₂ := (sq_le_sq₀ hb (hb.trans hc)).mpr hc
  have h₃ := (sq_le_sq₀ zero_le_one (zero_le_one.trans hs)).mpr hs
  rw [mul_pow] at h₂
  rw [one_pow] at h₃
  nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₁)]

theorem aux_lower (hP : Pᵀ = P) (hPP : P * P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ s ^ 2 * ‖L₂ (aux P (diagonal d)) x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  have hPx := apply_norm_le (norm_projection_le hP hPP) x
  rw [one_mul] at hPx
  calc
    ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq _).symm
    _ ≤ s ^ 2 * ⟪x, L₂ (aux P (diagonal d)) x⟫ := by
      rw [aux_inner hP hPP (show (diagonal d)ᵀ = diagonal d by simp)]
      exact scalar_lower hs (norm_nonneg _) hPx (diagonal_lower hs lower _)
    _ ≤ s ^ 2 * (‖x‖ * ‖L₂ (aux P (diagonal d)) x‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg s)
    _ = ‖x‖ * (s ^ 2 * ‖L₂ (aux P (diagonal d)) x‖) := mul_left_comm _ _ _

private theorem inverse_bound (h : ∀ x, ‖x‖ ≤ s ^ 2 * ‖L₂ D x‖) :
    IsUnit D ∧ ‖D⁻¹‖ ≤ s ^ 2 := by
  have hu : IsUnit D := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    have hxy := h (WithLp.toLp 2 (x - y))
    rw [toEuclideanCLM_toLp, mulVec_sub, he, sub_self, WithLp.toLp_zero, norm_zero,
      mul_zero] at hxy
    exact sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp (norm_le_zero_iff.mp hxy))
  refine ⟨hu, ?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg s)
  intro x
  have hx := h (L₂ D⁻¹ x)
  rwa [← mul_apply_eq_comp, ← map_mul, mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hu),
    map_one, one_apply_eq_self] at hx

/-- The auxiliary matrix is invertible, with inverse norm at most the square
of the reciprocal lower bound on diagonal entries. -/
theorem aux_bounds (hP : Pᵀ = P) (hPP : P * P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) :
    IsUnit (aux P (diagonal d)) ∧ ‖(aux P (diagonal d))⁻¹‖ ≤ s ^ 2 :=
  inverse_bound (aux_lower hP hPP hs lower)

/-- Exact rescaling of a projected subspace, including all norm bounds. -/
theorem diagonal_update_bounds (hP : Pᵀ = P) (hPP : P * P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) (upper : ∀ i, d i ≤ s) :
    let D := diagonal d
    let Q := update P D
    IsUnit (aux P D) ∧ ‖(aux P D)⁻¹‖ ≤ s ^ 2 ∧ ‖P‖ ≤ 1 ∧ ‖D‖ ≤ s ∧
      Qᵀ = Q ∧ Q * Q = Q ∧ ‖Q‖ ≤ 1 ∧ Set.range Q.mulVec = D.mulVec '' Set.range P.mulVec := by
  obtain ⟨hu, hi⟩ := aux_bounds hP hPP hs lower
  obtain ⟨hQ, hQQ, hr⟩ := diagonal_update hP hPP d hu
  exact ⟨hu, hi, norm_projection_le hP hPP, norm_diagonal_le hs lower upper,
    hQ, hQQ, norm_projection_le hQ hQQ, hr⟩

end XYSort.Projection


/-! Appendix A.3. Perturbations of the matrix inverse and projection update.
The bounds only require a submultiplicative norm and convergent geometric series. -/
namespace XYSort.ProjectionError
open Ring
variable {R : Type*} [NormedRing R]

private theorem times {A B : R} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A*B‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private theorem sandwich {D X : R} {s x : ℝ} (hd : ‖D‖ ≤ s) (hx : ‖X‖ ≤ x) :
    ‖D*X*D‖ ≤ s^2*x := by
  exact (times (times hd hx) hd).trans_eq (by ring)

/-- If the outer factors change by at most ε, bound the change of the sandwich. -/
private theorem outer {P Q X : R} {ε x : ℝ}
    (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 2) (he : ‖Q-P‖ ≤ ε) (hx : ‖X‖ ≤ x) :
    ‖Q*X*Q - P*X*P‖ ≤ 3*x*ε := by
  rw [show Q*X*Q - P*X*P = (Q-P)*X*Q + P*X*(Q-P) by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add (times (times he hx) hq)
    (times (times hp hx) he)).trans_eq (by ring))

variable [HasSummableGeomSeries R]

/-- The inverse estimate follows already from the geometric-series criterion
and the resolvent identity. In particular, the perturbed inverse exists. -/
theorem inverse_error {A B : R} {s ε : ℝ} (hA : IsUnit A) (hi : ‖inverse A‖ ≤ s^2)
    (h : ‖B-A‖ ≤ 4*s^2*ε) (small : 8*s^4*ε ≤ 1) :
    IsUnit B ∧ ‖inverse B‖ ≤ 2*s^2 ∧ ‖inverse B-inverse A‖ ≤ 8*s^6*ε := by
  let t := (A-B)*inverse A
  have ht : ‖t‖ ≤ 4*s^4*ε := by
    have h' : ‖A-B‖ ≤ 4*s^2*ε := (norm_sub_rev A B).le.trans h
    exact (times h' hi).trans_eq (by ring)
  have ht' : ‖t‖ ≤ 1/2 := by linarith
  have hB : IsUnit B := by
    have eq : (1-t)*A = B := by
      rw [show t = (A-B)*inverse A from rfl,sub_mul,one_mul,mul_assoc,
        inverse_mul_cancel _ hA,mul_one,sub_sub_cancel]
    exact eq ▸ (isUnit_one_sub_of_norm_lt_one (show ‖t‖ < 1 by linarith)).mul hA
  have eq : inverse B - inverse A = inverse B * t := by
    dsimp only [t]
    rw [← mul_assoc,mul_sub,inverse_mul_cancel _ hB,sub_mul,mul_assoc,
      mul_inverse_cancel _ hA,mul_one,one_mul]
  have bound : ‖inverse B‖ ≤ 2*s^2 := by
    have ht'' := norm_le_norm_sub_add (inverse B) (inverse A)
    rw [eq] at ht''
    linarith only [ht'',times (le_refl ‖inverse B‖) ht',hi]
  refine ⟨hB,bound,?_⟩
  rw [eq]
  exact (times bound ht).trans_eq (by ring)

def A (P D : R) := 1 - P + P * D^2 * P
def form (P D B : R) := D * P * B * P * D
noncomputable def step (P D : R) := form P D (inverse (A P D))

/-- Equation for the loss in updating a projection, p. 20. -/
theorem step_error {P Q D : R} {s ε : ℝ}
    (hs : 1 ≤ s) (hd : ‖D‖ ≤ s) (hp : ‖P‖ ≤ 1)
    (ha : IsUnit (A P D)) (hi : ‖inverse (A P D)‖ ≤ s^2)
    (he : ‖Q-P‖ ≤ ε) (small : 8*s^4*ε ≤ 1) :
    IsUnit (A Q D) ∧ ‖inverse (A Q D)‖ ≤ 2*s^2 ∧
      ‖step Q D - step P D‖ ≤ 16*s^8*ε := by
  have he0 : 0 ≤ ε := (norm_nonneg _).trans he
  have h2 : 1 ≤ s^2 := one_le_pow₀ hs
  have he1 : ε ≤ 1 := by
    have h4 : 1 ≤ s^4 := one_le_pow₀ hs
    nlinarith only [small, mul_le_mul_of_nonneg_right h4 he0, he0]
  have hq : ‖Q‖ ≤ 2 := by linarith only [norm_le_norm_sub_add Q P,hp,he,he1]
  have hD2 : ‖D^2‖ ≤ s^2 := by simpa only [pow_two] using times hd hd
  have diff : ‖A Q D - A P D‖ ≤ 4*s^2*ε := by
    rw [show A Q D - A P D = (Q*D^2*Q - P*D^2*P) - (Q-P) by unfold A; abel]
    refine (norm_sub_le_of_le (outer hp hq he hD2) he).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h2 he0]
  obtain ⟨unit,upper,ie⟩ := inverse_error ha hi diff small
  refine ⟨unit,upper,?_⟩
  let X := inverse (A Q D)
  let Y := inverse (A P D)
  have mid : ‖Q*X*Q - P*Y*P‖ ≤ 16*s^6*ε := by
    rw [show Q*X*Q - P*Y*P = Q*X*Q - P*X*P + P*(X-Y)*P by noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add (outer hp hq he upper) (sandwich hp ie)).trans ?_)
    have hh : s^2 ≤ s^6 := pow_le_pow_right₀ hs (by decide)
    linarith only [mul_le_mul_of_nonneg_right hh he0, mul_nonneg (show 0 ≤ s^6 by positivity) he0]
  change ‖form Q D X - form P D Y‖ ≤ _
  rw [show form Q D X - form P D Y = D*(Q*X*Q - P*Y*P)*D by unfold form; noncomm_ring]
  exact (sandwich hd mid).trans_eq (by ring)

end XYSort.ProjectionError

namespace XYSort.ProjectionError
variable {R : Type*} [NormedRing R]

theorem form_error {Q D U V : R} {s δ : ℝ}
    (hd : ‖D‖ ≤ s) (hq : ‖Q‖ ≤ 2) (h : ‖U - V‖ ≤ δ) :
    ‖form Q D U - form Q D V‖ ≤ 4*s^2*δ := by
  rw [show form Q D U - form Q D V = D*(Q*(U-V)*Q)*D by unfold form; noncomm_ring]
  exact (sandwich hd (sandwich hq h)).trans_eq (by ring)
end XYSort.ProjectionError

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (P W : Matrix ι ι ℝ) (d : ι → ℝ) (s : ℝ)
    (hP : Pᵀ = P) (hPP : P*P = P) (hs : 1 ≤ s)
    (hd : ∀ i, 1/s ≤ d i ∧ d i ≤ s) (hw : ‖W-P‖ ≤ 1/(8*s^4)) :
    let D := diagonal d
    let A := fun X : Matrix ι ι ℝ => 1 - X + X * D^2 * X
    let Q := fun X : Matrix ι ι ℝ => D * X * (A X)⁻¹ * X * D
    IsUnit (A P) ∧ ‖(A P)⁻¹‖ ≤ s^2 ∧
      (Q P)ᵀ = Q P ∧ Q P * Q P = Q P ∧ Set.range (Q P).mulVec = D.mulVec '' Set.range P.mulVec ∧
      IsUnit (A W) ∧ ‖(A W)⁻¹‖ ≤ 2*s^2 ∧ ‖Q W - Q P‖ ≤ 16*s^8*‖W-P‖ := by
  intro D A Q
  have lo : ∀ i, 1/s ≤ d i := fun i => (hd i).1
  have up : ∀ i, d i ≤ s := fun i => (hd i).2
  obtain ⟨u,h⟩ := XYSort.Projection.aux_bounds hP hPP hs lo
  obtain ⟨ht,hh,hr⟩ := XYSort.Projection.diagonal_update hP hPP d u
  refine ⟨u,h,ht,hh,hr,?_⟩
  have small : 8*s^4 * ‖W-P‖ ≤ 1 := by
    have hs' : 0 < s := by linarith
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8*s^4)).mp hw
  simp only [nonsing_inv_eq_ringInverse] at h
  dsimp only [Q]
  simp only [nonsing_inv_eq_ringInverse]
  exact XYSort.ProjectionError.step_error hs (XYSort.Projection.norm_diagonal_le hs lo up)
    (XYSort.Projection.norm_projection_le hP hPP) u h le_rfl small
