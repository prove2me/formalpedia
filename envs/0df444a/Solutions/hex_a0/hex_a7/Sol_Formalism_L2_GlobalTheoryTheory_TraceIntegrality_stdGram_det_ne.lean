-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.stdGram_det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:16:50.638324+00:00
-- url     : https://prove2.me/submissions/ce056823-ad3a-458f-be95-35f5fed13ad6

import Mathlib
import Definitions.hex_51.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColStd
import Definitions.hex_ff.hex_ac.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_KronDetScalar
import Definitions.hex_9d.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_Inhabit
import Definitions.hex_9f.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_GramMatrixDuality
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
import Theorems.hex_48.hex_0b.Thm_PI_SlopeSteps_gram_matrix_duality
import Theorems.hex_7a.hex_4b.Thm_PI_SlopeSteps_nabla_operator_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module MvPolynomial
open scoped Matrix TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.GradedWeylDivisibility
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {N r : ℕ} {ν : Fin N → ℕ} (hν : Antitone ν) (e : Basis (Fin r) ℤ (weyl ℤ N N le_rfl ν)) :
    (stdGram ν e).det ≠ 0 := by
  obtain ⟨r', ⟨e'⟩⟩ := PI.SlopeSteps.nabla_operator_basis N ν
  have h := (PI.SlopeSteps.gram_matrix_duality N ν r r' e e' hν).2
  intro h0
  have h1 : (PI.SlopeSteps.gramOf ν fun i => (e i : MvPolynomial (Fin N × Fin N) ℤ)).det = 0 := h0
  rw [h1, zero_mul] at h
  exact zero_ne_one h
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
