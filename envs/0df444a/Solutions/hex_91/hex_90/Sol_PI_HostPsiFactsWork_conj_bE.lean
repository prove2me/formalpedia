-- Prove2me | solution 1 for PI.HostPsiFactsWork.conj_bE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:43.744847+00:00
-- url     : https://prove2.me/submissions/8feac2ad-dca9-4557-93cb-da9ecb652a58

import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Definitions.hex_2e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_OnePsi
import Theorems.hex_f9.hex_3f.Thm_PI_HostPsiFactsWork_phi_sqrt_neg_discriminant
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply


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
theorem _root_.solution (H : Host R) :
    H.conj (H.sqd) = - H.sqd := by
  apply H.φ₀.injective
  rw [H.conjE_apply, map_neg, phi_sqrt_neg_discriminant, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring
end PI.HostPsiFactsWork
