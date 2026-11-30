-- Prove2me | solution 1 for PI.QuotSetU.UnitaryGroupMassFormula.unitary_hermitian_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:22:16.467859+00:00
-- url     : https://prove2.me/submissions/354ae57a-1e3b-4351-91b4-5146d80d8c25

import Definitions.hex_51.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_SsetGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_bd.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_MaximalCompactIsCompact
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul
import Theorems.hex_0d.hex_86.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_det
import Theorems.hex_9a.hex_39.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Matrix
noncomputable section
namespace PI.QuotSetU.UnitaryGroupMassFormula
open PI PI.QuotSetU
private lemma isClosed_UH' (k r : ℕ) : IsClosed (UH (Hpk k r)) := by
  rw [UH.eq_1]
  exact isClosed_eq
    ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id)
    continuous_const
private lemma one_mem_dualWeyl_complex (k r : ℕ) :
    (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) ∈ UH (Hpk k r) := by
  rw [UH.eq_1]
  simp
end PI.QuotSetU.UnitaryGroupMassFormula
end
end

set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula
open PI PI.QuotSetU
namespace PI.QuotSetU.UnitaryGroupMassFormula
theorem _root_.solution : UHGroup := by
  intro k r
  unfold IsMatGroup
  exact ⟨isClosed_UH' k r, one_mem_dualWeyl_complex k r, fun a ha b hb => uh_mul ha hb,
    fun a ha => ⟨uh_inv ha, Matrix.mul_nonsing_inv _ (uh_det ha)⟩⟩
end PI.QuotSetU.UnitaryGroupMassFormula
