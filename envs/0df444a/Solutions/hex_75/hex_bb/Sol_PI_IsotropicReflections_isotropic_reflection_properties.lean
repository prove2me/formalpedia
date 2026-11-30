-- Prove2me | solution 1 for PI.IsotropicReflections.isotropic_reflection_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:02:32.22793+00:00
-- url     : https://prove2.me/submissions/e7b7139f-3960-4d44-9f4b-14bb24bbd759

import Mathlib
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_07.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylConjugationFixedColumn_ReflectionScalarDualIsotropic
import Theorems.hex_f4.hex_88.Thm_PI_IsotropicReflections_reflection_mem_Glev_castSucc
import Theorems.hex_31.hex_40.Thm_PI_IsotropicReflections_g_mem_cast
import Theorems.hex_70.hex_ff.Thm_PI_IsotropicReflections_w1_commute_of_mem_Glev
import Theorems.hex_d3.hex_a7.Thm_PI_IsotropicReflections_reflection_hermitian_value

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.IsotropicReflections
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
variable {k r : ℕ}
namespace PI.IsotropicReflections
theorem _root_.solution : Formalism.FourierDecayAlt.Q.WeylLevelElementFacts := by
  intro k r l c hc
  exact ⟨reflection_mem_Glev_castSucc l c hc, fun g hg => ⟨g_mem_cast l g hg, w1_commute_of_mem_Glev l g hg c, reflection_hermitian_value l g hg c⟩⟩
end PI.IsotropicReflections
