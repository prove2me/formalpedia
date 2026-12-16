-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.petzSSA
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T21:14:39.952583+00:00
-- url     : https://prove2.me/submissions/6b95040f-e02e-4fa5-b5a9-6566777d06eb

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_99.hex_fe.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_strongSubadditivity
import Theorems.hex_17.hex_dd.Thm_QAlgorithms_Papers_Independent_Intakethird100_P84_equalityInStrongSubadditivity
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Kronecker Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Intakethird100.P51
open QAlgorithms.Papers.Independent.Intakethird100.P84 (equalityInStrongSubadditivity embed12)
open QAlgorithms.Papers.Independent.Dependency50.P21 (imaginaryPower spectralFunction imaginaryScalar marginalAB)
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open NormedSpace (exp)
set_option maxHeartbeats 900000

namespace ModularIdentity
variable {A B K W : Type} [Fintype A] [Fintype B] [Fintype K] [Fintype W]
    [DecidableEq A] [DecidableEq B] [DecidableEq K] [DecidableEq W]
set_option linter.unusedSectionVars false

-- Reassociate registers and tensor with the identity on the last one.
private def liftK (e : W ≃ A × K) : Mat A →⋆ₐ[ℂ] Mat W where
  toFun X := (X ⊗ₖ (1 : Mat K)).submatrix e e
  map_zero' := by simp
  map_add' X Y := by rw [add_kronecker]; rfl
  map_one' := by simp
  map_mul' X Y := by rw [submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker]
    ext i j; simp [one_apply]
  map_star' X := by simp [Matrix.star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_submatrix]

private def front (A : Type) [Fintype A] [DecidableEq A] :
    Mat B →⋆ₐ[ℂ] Mat (A × B) where
  toFun X := (1 : Mat A) ⊗ₖ X
  map_zero' := by simp
  map_add' X Y := by rw [kronecker_add]
  map_one' := by simp
  map_mul' X Y := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, kronecker_smul]
    simp
  map_star' X := by simp [Matrix.star_eq_conjTranspose, conjTranspose_kronecker]

private def red (e : W ≃ A × K) (X : Mat W) : Mat A :=
  fun i j => ∑ k, X (e.symm (i,k)) (e.symm (j,k))

private lemma red_pd [Nonempty K] (e : W ≃ A × K) {X : Mat W} (h : X.PosDef) :
    (red e X).PosDef := by
  have eq : red e X = ∑ k : K, X.submatrix (fun i => e.symm (i,k))
      (fun i => e.symm (i,k)) := by
    ext i j; simp [red, Matrix.sum_apply]
  rw [eq]
  exact posDef_sum Finset.univ_nonempty fun k _ =>
    h.submatrix fun i j hij => congrArg Prod.fst (e.symm.injective hij)

private lemma exp_pow {X : Mat A} (h : X.PosDef) (t : ℝ) :
    imaginaryExp t (logMatrix X) = imaginaryPower X t := by
  let U := h.1.eigenvectorUnitary
  let V : (Mat A)ˣ := ⟨U, (U : Mat A)ᴴ, Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩
  let d := fun i => (Real.log (h.1.eigenvalues i) : ℂ)
  have e : logMatrix X = V.val * diagonal d * (↑V⁻¹ : Mat A) := by
    rw [logMatrix, h.1.cfc_eq]
    rfl
  rw [imaginaryExp, e, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.exp_units_conj]
  rw [← diagonal_smul, Matrix.exp_diagonal, imaginaryPower, spectralFunction, dif_pos h.1]
  have eq : exp (((t : ℂ) * Complex.I) • d) = fun i => imaginaryScalar t (h.1.eigenvalues i) := by
    funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul, imaginaryScalar,
      if_neg (h.eigenvalues_pos i).ne', Complex.ofReal_mul]
    unfold d
    congr 1; ring
  rw [eq]
  rfl

private lemma lift_exp (f : Mat A →⋆ₐ[ℂ] Mat B) (X : Mat A) (t : ℝ) :
    imaginaryExp t (f X) = f (imaginaryExp t X) := by
  let : NormedAlgebra ℚ (Mat A) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Mat B) := .restrictScalars ℚ ℂ _
  have hf : Continuous f := f.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  rw [imaginaryExp, imaginaryExp, NormedSpace.map_exp f hf, map_smul]

private lemma cancel (X : Mat A) (t : ℝ) : imaginaryExp t X * imaginaryExp (-t) X = 1 := by
  let : NormedAlgebra ℚ (Mat A) := .restrictScalars ℚ ℂ _
  rw [imaginaryExp, imaginaryExp, Complex.ofReal_neg, neg_mul, neg_smul,
    ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

private lemma rearrange (X R S Z : Mat A) :
    (∀ t, imaginaryExp t X * imaginaryExp (-t) R = imaginaryExp t S * imaginaryExp (-t) Z) ↔
    (∀ t, imaginaryExp t R * imaginaryExp (-t) Z = imaginaryExp t X * imaginaryExp (-t) S) := by
  constructor
  · intro h t
    have e := h (-t)
    rw [neg_neg] at e
    have p := congrArg (fun M => imaginaryExp t X * M * imaginaryExp (-t) Z) e
    simp only [← Matrix.mul_assoc, cancel, Matrix.one_mul] at p
    simpa only [Matrix.mul_assoc, cancel, Matrix.mul_one] using p
  · intro h t
    have e := h (-t)
    rw [neg_neg] at e
    have p := congrArg (fun M => imaginaryExp t X * M * imaginaryExp (-t) Z) e
    simp only [← Matrix.mul_assoc, cancel, Matrix.one_mul] at p
    simpa only [Matrix.mul_assoc, cancel, Matrix.mul_one] using p

private lemma ab (X : Mat (A × B)) :
    liftAB (C := K) X = liftK (Equiv.prodAssoc A B K).symm X := by
  ext ⟨a,b,c⟩ ⟨d,e,f⟩; simp [liftK, liftAB, one_apply, mul_ite]

private lemma bc (X : Mat (B × K)) :
    liftBC (A := A) X = front A X := by
  ext ⟨a,b,c⟩ ⟨d,e,f⟩; simp [front, liftBC, one_apply, ite_mul]

private lemma middle (X : Mat B) :
    liftB (A := A) (C := K) X = front A (liftK (Equiv.refl (B × K)) X) := by
  ext ⟨a,b,c⟩ ⟨d,e,f⟩
  by_cases h : a = d <;> simp [h, liftK, front, liftB, one_apply, mul_ite]

private lemma bridge [Nonempty A] [Nonempty B] [Nonempty K] (rho : Mat (A × B × K))
    (h : FaithfulDensity rho) :
    SSAlogCondition rho ↔
      ∀ t : ℝ, imaginaryPower rho t * liftAB (imaginaryPower (marginalAB rho) (-t)) =
        liftBC (imaginaryPower (traceLeft rho) t) *
        liftB (imaginaryPower (traceRight (traceLeft rho)) (-t)) := by
  have H := equalityInStrongSubadditivity rho ⟨h.1.posSemidef,h.2⟩
  have da := Subsingleton.elim (Classical.decEq A) (inferInstance : DecidableEq A)
  have db := Subsingleton.elim (Classical.decEq B) (inferInstance : DecidableEq B)
  have dk := Subsingleton.elim (Classical.decEq K) (inferInstance : DecidableEq K)
  dsimp only [inferInstance] at da db dk
  rw [← da, ← db, ← dk]
  let : DecidableEq A := Classical.decEq _
  let : DecidableEq B := Classical.decEq _
  let : DecidableEq K := Classical.decEq _
  specialize H h.1.isUnit
  have eq := H.2.symm.trans H.1
  unfold SSAlogCondition logMatrix
  simp only [bc, middle]
  exact eq
end ModularIdentity
open ModularIdentity

theorem solution {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] [Nonempty B] [Nonempty C] (rho : Mat (A × (B × C))) (h : FaithfulDensity rho) :
    let L12 := liftAB (logMatrix (marginalAB rho))
    let L23 := liftBC (logMatrix (traceLeft rho))
    let L2 := liftB (logMatrix (traceRight (traceLeft rho)))
    let P := ∀ t : ℝ, imaginaryExp t L12 * imaginaryExp (-t) L2 =
      imaginaryExp t (logMatrix rho) * imaginaryExp (-t) L23
    (ssaGap rho = 0 ↔ SSAlogCondition rho) ∧ (SSAlogCondition rho ↔ P) ∧
    (ssaGap rho = 0 → ∀ t : ℝ, imaginaryExp t (L12 - L2 + L23) =
      imaginaryExp t L12 * imaginaryExp (-t) L2 * imaginaryExp t L23) := by
  dsimp only
  have hx := h.1
  have pab : (marginalAB rho).PosDef := red_pd (Equiv.prodAssoc A B C).symm hx
  have pbc : (traceLeft rho).PosDef := red_pd (Equiv.prodComm A (B × C)) hx
  have pb : (traceRight (traceLeft rho)).PosDef := red_pd (Equiv.refl (B × C)) pbc
  have first := (strongSubadditivity rho h).2
  have second : SSAlogCondition rho ↔
      ∀ t, imaginaryExp t (liftAB (logMatrix (marginalAB rho))) *
        imaginaryExp (-t) (liftB (logMatrix (traceRight (traceLeft rho)))) =
        imaginaryExp t (logMatrix rho) * imaginaryExp (-t) (liftBC (logMatrix (traceLeft rho))) := by
    rw [← rearrange, bridge rho h]
    apply forall_congr'
    intro t
    simp only [ab, bc, middle, lift_exp, exp_pow hx, exp_pow pab, exp_pow pbc, exp_pow pb]
  refine ⟨first, second, fun he t => ?_⟩
  have hc := first.mp he
  have e := second.mp hc t
  unfold SSAlogCondition at hc
  have z : liftAB (logMatrix (marginalAB rho)) - liftB (logMatrix (traceRight (traceLeft rho))) +
      liftBC (logMatrix (traceLeft rho)) = logMatrix rho := by
    rw [sub_eq_iff_eq_add.mp hc]
    abel
  rw [e, z, Matrix.mul_assoc, show imaginaryExp (-t) (liftBC (A := A) (logMatrix (traceLeft rho))) *
      imaginaryExp t (liftBC (logMatrix (traceLeft rho))) = 1 by
        simpa only [neg_neg] using cancel (liftBC (A := A) (logMatrix (traceLeft rho))) (-t),
    Matrix.mul_one]
end
