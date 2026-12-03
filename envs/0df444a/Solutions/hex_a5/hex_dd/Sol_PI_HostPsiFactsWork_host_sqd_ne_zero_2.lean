-- Prove2me | solution 2 for PI.HostPsiFactsWork.host_sqd_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:08:52.482241+00:00
-- url     : https://prove2.me/submissions/df0be368-3550-4e7b-955d-58bf7f70f33c

import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Definitions.hex_2e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_OnePsi
import Theorems.hex_f9.hex_3f.Thm_PI_HostPsiFactsWork_phi_sqrt_neg_discriminant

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
theorem _root_.solution (H : Host R) : H.sqd ≠ 0 := by
  intro h0
  have hm := phi_sqrt_neg_discriminant H
  rw [h0, map_zero] at hm
  have hd : (0 : ℝ) < Real.sqrt (H.d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast H.hyp.2.1.pos)
  rcases mul_eq_zero.1 hm.symm with h | h
  · exact Complex.I_ne_zero h
  · exact hd.ne' (by exact_mod_cast h)
end PI.HostPsiFactsWork
