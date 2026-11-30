-- Prove2me | solution 1 for PI.HostPsiFactsWork.mk_conj_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:01:35.111177+00:00
-- url     : https://prove2.me/submissions/2a3fe8b8-c592-4317-bee0-52dec1a6362b

import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Definitions.hex_2e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_OnePsi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits
open PI PI.HostPsiFactsWork
variable {R : Ranks}
namespace PI.HostPsiFactsWork
theorem _root_.solution (H : Host R) (φ : H.E →+* ℂ) :
    InfinitePlace.mk ((starRingEnd ℂ).comp φ) = InfinitePlace.mk φ := by
  have : (starRingEnd ℂ).comp φ = ComplexEmbedding.conjugate φ := by
    ext x; rfl
  rw [this, InfinitePlace.mk_conjugate_eq]
end PI.HostPsiFactsWork
