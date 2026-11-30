-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.Gram.rel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:10:49.661943+00:00
-- url     : https://prove2.me/submissions/e513fe10-04e0-4f26-9b94-198a86ad94da

import Definitions.hex_b7.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFdGramCut
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_UnipotentHaarConjInvariant
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_9b.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_GfEqOfZhat
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_57.hex_79.Thm_PI_PolynomialProperness_one_mem_UW
import Theorems.hex_1c.hex_5d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_one_mem_UW
import Theorems.hex_0c.hex_61.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_one_mem_UW
import Theorems.hex_a5.hex_78.Thm_PI_UnitaryGroupMassFormula_DLm_unipotent_integral_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ}
namespace PI.UnitaryGroupMassFormula.DLm.Gram
theorem _root_.solution (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {a b x y : B.Mat k r} (hx : x ∈ C2.N0set k r z)
    (hy : y ∈ C2.N0set k r z') (hb : b = x * a * y) : Rel z z' a b := by
  have Gz := PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed k r z hz
  have Gz' := PI.UnitaryGroupMassFormula.DLm.unipotent_integral_closed k r z' hz'
  have hux := Gz.unit x hx
  refine ⟨x⁻¹, Gz.inv_mem x hx, 1, Gz.one_mem, y, hy, 1, Gz'.one_mem, 1, one_mem_UW z, 1, one_mem_UW z', ?_, ?_⟩
  · rw [Matrix.nonsing_inv_nonsing_inv x hux, hb]; simp
  · simp
end PI.UnitaryGroupMassFormula.DLm.Gram
