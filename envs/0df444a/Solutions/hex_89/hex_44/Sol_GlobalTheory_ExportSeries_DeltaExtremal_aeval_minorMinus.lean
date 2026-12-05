-- Prove2me | solution 1 for GlobalTheory.ExportSeries.DeltaExtremal.aeval_minorMinus
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:00.137805+00:00
-- url     : https://prove2.me/submissions/e3b6b49e-4f19-447d-816f-c1bcef2479bc

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_4d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenMDetNeZeroOfNontrivial
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockMinorProductEqSignDualWeylExtremalVector
import Theorems.hex_69.hex_d5.Thm_GlobalTheory_ExportSeries_DeltaExtremal_det_inv_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DeltaExtremal
variable {D : D7} {m n : ℕ}
theorem solution (p : D.what₂.Tau → ℕ) (y : GLR D n) (τ : D.what₂.Tau) {k : ℕ} (hm : p τ + k ≤ m) (hn : k ≤ n) :
    MvPolynomial.aeval (fockPt p y) (minorMinus τ (p τ) k : PolF D m n) =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : ℂ) * (lead (y τ).val (n - k) * ((y τ).val.det)⁻¹) := by
  rw [minorMinus, AlgHom.map_det, ← det_inv_rev hn, ← Matrix.det_permute', ← Matrix.det_transpose]
  congr 1
  ext b a
  have ha := a.isLt
  have hb := b.isLt
  have h1 : p τ + b.val < m ∧ n - k + a.val < n := ⟨by omega, by omega⟩
  have h2 : ¬ p τ + b.val < p τ := by omega
  have h3 : p τ + b.val - p τ < n := by omega
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, varF, dif_pos h1, MvPolynomial.aeval_X, fockPt,
    if_neg h2, dif_pos h3, Matrix.submatrix_apply, Matrix.transpose_apply, id]
  refine congrArg₂ _ (congrArg Fin.rev (Fin.ext ?_)) (Fin.ext ?_)
  · simp
  · simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE]
    omega
