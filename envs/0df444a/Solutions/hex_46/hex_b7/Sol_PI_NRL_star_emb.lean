-- Prove2me | solution 1 for PI.NRL.star_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:43:26.486978+00:00
-- url     : https://prove2.me/submissions/86e6a663-1651-4ac9-bd13-6b119b97e7b0

import Mathlib
import Definitions.hex_24.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_NormRepStepOfTrace
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_ae.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_StarSqrtMinusD
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.FrobeniusOrbits Polynomial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRL
theorem _root_.solution (D : D7) (x : D.host.E) : D.host.φ₀ (star x) = conj (D.host.φ₀ x) := by
  haveI := D.host.isCMField_hostE
  show D.host.φ₀ (NumberField.IsCMField.complexConj D.host.E x) = _
  exact NumberField.IsCMField.complexEmbedding_complexConj D.host.E D.host.φ₀ x
end PI.NRL
