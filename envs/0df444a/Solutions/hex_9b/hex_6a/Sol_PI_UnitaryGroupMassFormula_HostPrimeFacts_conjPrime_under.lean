-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HostPrimeFacts.conjPrime_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:46.2757+00:00
-- url     : https://prove2.me/submissions/19c0e2d9-686e-47e3-ae9c-c64f9b30fed1

import Definitions.hex_1b.hex_04.Def_Formalism_PeriodIntegrals_EtaHostFacts
import Definitions.hex_e5.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HostPrimeSplitting_DSplit
import Theorems.hex_19.hex_6a.Thm_PI_UnitaryGroupMassFormula_HostPrimeFacts_cE_inv_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Ideal
open scoped Pointwise
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HostPrimeFacts
variable {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R)
namespace PI.UnitaryGroupMassFormula.HostPrimeFacts
theorem _root_.solution (P : HeightOneSpectrum (𝓞 H.E)) :
    (conjPrime H P).under (𝓞 H.F) = P.under (𝓞 H.F) := by
  apply HeightOneSpectrum.ext
  ext x
  show algebraMap (𝓞 H.F) (𝓞 H.E) x ∈ cE H • P.asIdeal ↔ algebraMap (𝓞 H.F) (𝓞 H.E) x ∈ P.asIdeal
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, cE_inv_fix]
end PI.UnitaryGroupMassFormula.HostPrimeFacts
