-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.naimark
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T22:17:23.035613+00:00
-- url     : https://prove2.me/submissions/225faf10-b15d-4b47-afe7-5fcd8d0c890e

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
noncomputable section
open Matrix QAlgorithms
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder Kronecker
open QAlgorithms.Papers.Independent.Intakethird100.P51
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Information100.P56 (entropy holevo IsLaw)
open QAlgorithms.Papers.Independent.Information100.P27 (average shannon)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy marginalAB channelAdjoint IsSupported)
open QAlgorithms.Papers.Independent.Dependency50.P35 (marginalAC)
open QAlgorithms.Papers.Independent.Gap48.P19 (shannonNats)
open QAlgorithms.Papers.Independent.Gap48.P33 (measurementInformation)
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma rootHerm (X : Mat I) : (cfc Real.sqrt X).IsHermitian :=
  cfc_predicate _ _

private lemma rootSq {X : Mat I} (h : X.PosSemidef) :
    cfc Real.sqrt X * cfc Real.sqrt X = X := by
  rw [h.1.cfc_eq]
  conv => rhs; rw [h.1.spectral_theorem]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, diagonal_mul_diagonal]
  congr 2
  ext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]

theorem solution {A O : Type}
    [Fintype A] [Fintype O]
    [DecidableEq A] [DecidableEq O]
    [Nonempty A] [Nonempty O] (E : O → Mat A) (hE : IsPOVM E) :
    let V := krausV (fun b => cfc Real.sqrt (E b))
    Vᴴ * V = 1 ∧ IsPOVM (coordinatePVM (A := A) (O := O)) ∧
    (∀ b c : O, coordinatePVM (A := A) b * coordinatePVM c =
      if b = c then coordinatePVM b else 0) ∧
    (∀ rho : Mat A, IsDensityMatrix rho → ∀ b,
      effectProb (coordinatePVM b) (V * rho * Vᴴ) = effectProb (E b) rho) := by
  let S b := cfc Real.sqrt (E b)
  let V := krausV S
  let P : O → Mat (A × O) := coordinatePVM
  have sq b : (S b)ᴴ * S b = E b := by
    unfold S
    rw [(rootHerm _).eq, rootSq (hE.1 b)]
  have pv (b : O) (i : A) (c : O) (j : A) :
      (P b * V) (i,c) j = if c = b then S b i j else 0 := by
    by_cases h : b = c <;>
      simp [P, coordinatePVM, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
        Matrix.one_apply, single_apply, eq_comm (a := c) (b := b), h, V, krausV]
  have orth (b c : O) : P b * P c = if b = c then P b else 0 := by
    unfold P coordinatePVM Matrix.kronecker
    rw [← mul_kronecker_mul, Matrix.one_mul]
    by_cases h : b = c
    · subst c; simp
    have z : (single b b 1 : Mat O) * single c c 1 = 0 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases a : b = k
      · subst k; simp [single_apply, Ne.symm h]
      simp [single_apply, a]
    simp [h, z]
  have tot : ∑ b, P b = 1 := by
    ext ⟨i,b⟩ ⟨j,c⟩
    by_cases e : i = j <;> by_cases f : b = c <;>
      simp [P, coordinatePVM, Matrix.sum_apply, Matrix.one_apply, single_apply, e, f]
  have comp (b : O) : Vᴴ * (P b * V) = E b := by
    rw [← sq b]
    ext i j
    simp [Matrix.mul_apply, Fintype.sum_prod_type, pv, V, krausV]
  have iso : Vᴴ * V = 1 := by
    have k := congrArg (fun Z => Vᴴ * (Z * V)) tot
    change Vᴴ * ((∑ b, P b) * V) = Vᴴ * (1 * V) at k
    rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.one_mul] at k
    simpa only [comp, hE.2] using k.symm
  refine ⟨iso, ⟨fun b => ?_,tot⟩, orth, fun rho _ b => ?_⟩
  · have h : (P b)ᴴ = P b := by simp [P, coordinatePVM, conjTranspose_kronecker]
    have q := posSemidef_conjTranspose_mul_self (P b)
    rwa [h, orth, if_pos rfl] at q
  change (P b * (V * rho * Vᴴ)).trace.re = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, comp]
  rfl

end
