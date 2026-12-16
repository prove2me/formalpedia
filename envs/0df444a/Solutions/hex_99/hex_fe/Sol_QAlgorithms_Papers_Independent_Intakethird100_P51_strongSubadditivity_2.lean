-- Prove2me | solution 2 for QAlgorithms.Papers.Independent.Intakethird100.P51.strongSubadditivity
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T20:45:11.186366+00:00
-- url     : https://prove2.me/submissions/e7bcdfa3-4bd2-425c-b66c-83f70badf5a6

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_a2.hex_16.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_partialTraceMonotonicity
noncomputable section
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)
open QAlgorithms.Papers.Independent.Intakethird100.P51 (logMatrix)
set_option maxHeartbeats 800000

open QAlgorithms
open scoped MatrixOrder Kronecker
open QAlgorithms.Papers.Independent.Information100.P56 (entropy)
open QAlgorithms.Papers.Independent.Dependency50.P21 (marginalAB)
open QAlgorithms.Papers.Independent.Intakethird100.P51
namespace TraceSSA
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

private lemma lift_pd (e : W ≃ A × K) {X : Mat A} (h : X.PosDef) :
    (liftK e X).PosDef := (h.kronecker PosDef.one).submatrix e.injective

private lemma log_ref (e : W ≃ A × K) {X : Mat A} (h : X.PosDef) {a : ℝ} (ha : 0 < a) :
    CFC.log (a • liftK e X) = Real.log a • (1 : Mat W) + liftK e (CFC.log X) := by
  rw [CFC.log_smul' _ ha (lift_pd e h).isStrictlyPositive, Algebra.algebraMap_eq_smul_one]
  have hc : Continuous (liftK e) := (liftK e).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  exact congrArg (_ + ·) (StarAlgHomClass.map_cfc (liftK e) Real.log X
    (X.finite_real_spectrum.continuousOn _) hc h.1 (lift_pd e h).1).symm

-- Partial trace over the last register after reindexing by e.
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

private lemma red_trace (e : W ≃ A × K) (X : Mat W) : (red e X).trace = X.trace := by
  rw [Matrix.trace, Matrix.trace, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rfl

private lemma pairing (e : W ≃ A × K) (X : Mat W) (Y : Mat A) :
    (X * liftK e Y).trace = (red e X * Y).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, red, Finset.sum_mul]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp [liftK, one_apply, mul_ite]

private lemma lift_trace (e : W ≃ A × K) (X : Mat A) :
    (liftK e X).trace = (Fintype.card K : ℂ) * X.trace := by
  rw [Matrix.trace, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp [liftK, Matrix.trace, Finset.mul_sum]

private lemma drop_ref (X : Mat (A × B)) :
    traceLeft (liftK (Equiv.prodAssoc A B K).symm X) =
      liftK (Equiv.refl (B × K)) (traceLeft X) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [traceLeft, liftK, Finset.sum_mul]

private lemma twice (X : Mat (A × B × K)) :
    traceLeft (marginalAB X) = traceRight (traceLeft X) := by
  ext i j
  exact Finset.sum_comm

private lemma xlog {X : Mat A} (h : X.PosDef) :
    cfc (fun x : ℝ => x * Real.log x) X = X * cfc Real.log X := by
  rw [h.1.cfc_eq, h.1.cfc_eq]
  conv => rhs; lhs; rw [h.1.spectral_theorem]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext i
  simp

private lemma rel [Nonempty K] (e : W ≃ A × K) {X : Mat W} (h : X.PosDef)
    (ht : X.trace = 1) {a : ℝ} (ha : 0 < a) :
    (relativeEntropy X (a • liftK e (red e X))).toReal =
      entropy (red e X) - entropy X - Real.log a := by
  have hr := red_pd e h
  have hp : (a • liftK e (red e X)).PosDef := (lift_pd e hr).smul ha
  have hi : Function.Injective (a • liftK e (red e X)).mulVecLin :=
    mulVec_injective_iff_isUnit.mpr hp.isUnit
  have hs : IsSupported X (a • liftK e (red e X)) := by
    unfold IsSupported
    rw [LinearMap.ker_eq_bot.mpr hi]
    exact bot_le
  have hl := log_ref e hr ha
  unfold CFC.log at hl
  rw [relativeEntropy, if_pos hs, EReal.toReal_coe, hl, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, trace_sub, trace_add, trace_smul, ht, pairing,
    Complex.real_smul, mul_one, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  unfold entropy
  rw [xlog hr]
  ring

private lemma normalized [Nonempty K] (e : W ≃ A × K) {X : Mat A} (hx : X.trace = 1) :
    ((Fintype.card K : ℝ)⁻¹ • liftK e X).trace = 1 := by
  rw [trace_smul, lift_trace, hx, mul_one, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, inv_mul_cancel₀]
  exact_mod_cast Fintype.card_ne_zero

private lemma log_AB (X : Mat (A × B)) :
    liftK (Equiv.prodAssoc A B K).symm X = liftAB X := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  simp [liftK, liftAB, one_apply, mul_ite]

private lemma log_BC (X : Mat (B × K)) (Y : Mat B) (z : ℝ) :
    Matrix.kronecker (1 : Mat A) (X - (z • 1 + liftK (Equiv.refl (B × K)) Y)) =
      liftBC X - (z • (1 : Mat (A × B × K)) + liftB Y) := by
  ext ⟨i,j,k⟩ ⟨l,m,n⟩
  by_cases h : i = l
  · subst l
    simp [liftBC, liftB, liftK, one_apply, mul_ite]
  simp [liftBC, liftB, liftK, one_apply, h]

end TraceSSA

open TraceSSA
theorem solution {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [Nonempty A] [Nonempty B] [Nonempty C] (rho : Mat (A × (B × C))) (h : FaithfulDensity rho) :
    0 ≤ ssaGap rho ∧ (ssaGap rho = 0 ↔ SSAlogCondition rho) := by
  let e := (Equiv.prodAssoc A B C).symm
  let f := Equiv.refl (B × C)
  let a := (Fintype.card C : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  let gamma := a • liftK e (marginalAB rho)
  have pab : (marginalAB rho).PosDef := red_pd e h.1
  have pbc : (traceLeft rho).PosDef := red_pd (Equiv.prodComm A (B × C)) h.1
  have pb : (traceRight (traceLeft rho)).PosDef := red_pd f pbc
  have tg : gamma.trace = 1 := normalized e ((red_trace e rho).trans h.2)
  have pg : gamma.PosDef := (lift_pd e pab).smul ha
  have tb : (traceLeft rho).trace = 1 := (red_trace (Equiv.prodComm A (B × C)) rho).trans h.2
  have dg : traceLeft gamma = a • liftK f (traceRight (traceLeft rho)) := by
    have he : traceLeft gamma = a • traceLeft (liftK e (marginalAB rho)) := by
      ext i j; simp [traceLeft, gamma, Finset.smul_sum]
    rw [he, drop_ref, twice]
  have m := partialTraceMonotonicity rho gamma h.1 pg (h.2.trans tg.symm)
  rw [dg] at m
  have gap : ssaGap rho = (relativeEntropy rho gamma).toReal -
      (relativeEntropy (traceLeft rho) (a • liftK f (traceRight (traceLeft rho)))).toReal := by
    change ssaGap rho = (relativeEntropy rho (a • liftK e (red e rho))).toReal -
      (relativeEntropy (traceLeft rho) (a • liftK f (red f (traceLeft rho)))).toReal
    rw [rel e h.1 h.2 ha, rel f pbc tb ha]
    change ssaGap rho = entropy (marginalAB rho) - entropy rho - Real.log a -
      (entropy (traceRight (traceLeft rho)) - entropy (traceLeft rho) - Real.log a)
    unfold ssaGap
    ring
  rw [gap, sub_eq_zero, eq_comm, m.2]
  refine ⟨sub_nonneg.mpr m.1, ?_⟩
  have hab := log_ref e pab ha
  have hb := log_ref f pb ha
  unfold CFC.log at hab hb
  unfold SSAlogCondition logMatrix gamma
  rw [hab, hb, log_AB, log_BC, add_comm (Real.log a • _), sub_add_eq_sub_sub,
    add_comm (Real.log a • _), sub_add_eq_sub_sub, sub_left_inj]
end
