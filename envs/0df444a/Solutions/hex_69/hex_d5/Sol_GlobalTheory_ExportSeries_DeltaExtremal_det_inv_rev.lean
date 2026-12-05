-- Prove2me | solution 1 for GlobalTheory.ExportSeries.DeltaExtremal.det_inv_rev
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:02:49.574393+00:00
-- url     : https://prove2.me/submissions/0da5d680-22ad-40f2-a44e-475ecae45a1f

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_4d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GenMDetNeZeroOfNontrivial
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockMinorProductEqSignDualWeylExtremalVector
import Theorems.hex_4d.hex_cf.Thm_GlobalTheory_ValCmp_exists_equiv_castLE_rev
import Theorems.hex_1b.hex_45.Thm_GlobalTheory_ValCmp_jacobi_blocks_of_mul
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
theorem solution {n k : ℕ} (hk : k ≤ n) (y : GL (Fin n) ℂ) :
    (Matrix.of fun a b : Fin k => (y⁻¹).val (Fin.rev (Fin.castLE hk a)) (Fin.rev (Fin.castLE hk b))).det =
      lead y.val (n - k) * (y.val.det)⁻¹ := by
  obtain ⟨e, hl, hr⟩ := GlobalTheory.ValCmp.exists_equiv_castLE_rev hk
  have hj := GlobalTheory.ValCmp.jacobi_blocks_of_mul (y.val.submatrix e e) ((y⁻¹).val.submatrix e e) 1 (by
    rw [Matrix.submatrix_mul_equiv, Units.mul_inv, one_smul, Matrix.submatrix_one_equiv])
  have e1 : (y.val.submatrix e e).toBlocks₁₁ =
      y.val.submatrix (Fin.castLE (Nat.sub_le n k)) (Fin.castLE (Nat.sub_le n k)) := by
    ext a b
    simp [Matrix.toBlocks₁₁, hl]
  have e2 : ((y⁻¹).val.submatrix e e).toBlocks₂₂ =
      Matrix.of fun a b : Fin k => (y⁻¹).val (Fin.rev (Fin.castLE hk a)) (Fin.rev (Fin.castLE hk b)) := by
    ext a b
    simp only [Matrix.toBlocks₂₂, hr, Matrix.of_apply, Matrix.submatrix_apply]
  rw [e1, e2, one_pow, one_mul, Matrix.det_submatrix_equiv_self] at hj
  rw [← hj, lead, dif_pos (Nat.sub_le n k), Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
