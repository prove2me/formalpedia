-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P51.liebConcavity
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T20:33:05.305104+00:00
-- url     : https://prove2.me/submissions/4938e370-8876-4ef6-a3e0-024117b37a2a

import Definitions.hex_ff.hex_41.Def_QAlgorithms_Papers_Independent_Intakethird100_P51
import Theorems.hex_ad.hex_4e.Thm_TroppMatrixConcentration_lieb_concavity
noncomputable section
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Information100.P63 (Mat)
open QAlgorithms.Papers.Independent.Dependency50.P21 (relativeEntropy IsSupported)
open QAlgorithms.Papers.Independent.Intakethird100.P51 (logMatrix)
set_option maxHeartbeats 800000

private def renameReg {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) : Mat A →⋆ₐ[ℂ] Mat B where
  __ := (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom
  map_star' _X := rfl

private lemma reTrace {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (H X : Mat A) (hx : X.PosDef) :
    TroppMatrixConcentration.traceExp
      (renameReg e H + TroppMatrixConcentration.matrixLog (renameReg e X)) =
      (NormedSpace.exp (H + logMatrix X)).trace.re := by
  let : NormedAlgebra ℚ (Mat A) := .restrictScalars ℚ ℂ _
  let : NormedAlgebra ℚ (Mat B) := .restrictScalars ℚ ℂ _
  have hc : Continuous (renameReg e) := (renameReg e).toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hlog : renameReg e (logMatrix X) = TroppMatrixConcentration.matrixLog (renameReg e X) := by
    have h : (renameReg e X).PosDef := hx.submatrix e.symm.injective
    exact StarAlgHomClass.map_cfc (renameReg e) Real.log X
      (Set.Finite.continuousOn X.finite_real_spectrum _) hc hx.1 h.1
  have tr (Y : Mat A) : (renameReg e Y).trace = Y.trace := Equiv.sum_comp e.symm (fun i => Y i i)
  unfold TroppMatrixConcentration.traceExp TroppMatrixConcentration.matrixExp
  rw [← hlog, ← map_add, ← NormedSpace.map_exp _ hc, tr]

theorem solution {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (L X Y : Mat A) (hL : L.IsHermitian) (hX : X.PosDef) (hY : Y.PosDef)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (NormedSpace.exp (L + logMatrix X)).trace.re +
      (1 - t) * (NormedSpace.exp (L + logMatrix Y)).trace.re ≤
    (NormedSpace.exp (L + logMatrix ((t : ℂ) • X + ((1 - t : ℝ) : ℂ) • Y))).trace.re := by
  let e := Fintype.equivFin A
  let : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  have h := TroppMatrixConcentration.lieb_concavity (renameReg e L)
    (hL.submatrix e.symm)
  have hx : (renameReg e X).PosDef := hX.submatrix e.symm.injective
  have hy : (renameReg e Y).PosDef := hY.submatrix e.symm.injective
  have ht := sub_nonneg.mpr ht1
  have hs : t + (1 - t) = 1 := by ring
  have hxy : (t • X + (1 - t) • Y).PosDef := by
    rcases ht0.eq_or_lt with he | he
    · subst t; simpa using hY
    exact (hX.smul he).add_posSemidef (hY.posSemidef.smul ht)
  have hi := h.2 hx hy ht0 ht hs
  have mapreal (a : ℝ) (Z : Mat A) : renameReg e (a • Z) = a • renameReg e Z := rfl
  have smulreal (a : ℝ) (Z : Mat A) : (a : ℂ) • Z = a • Z := by
    ext i j; simp [Complex.real_smul]
  rw [smulreal, smulreal, ← reTrace e L X hX, ← reTrace e L Y hY, ← reTrace e L _ hxy,
    map_add, mapreal, mapreal]
  exact hi

end
