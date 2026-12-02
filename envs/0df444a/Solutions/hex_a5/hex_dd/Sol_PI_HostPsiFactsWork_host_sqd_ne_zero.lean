-- Prove2me | solution 1 for PI.HostPsiFactsWork.host_sqd_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:24:05.635032+00:00
-- url     : https://prove2.me/submissions/043b5a95-c88d-4f5e-8c22-1da7707f3bde

import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Definitions.hex_2e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_OnePsi
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
theorem _root_.solution (H : Host R) : H.sqd ≠ 0  := by
  intro h
  have h2 := H.sqd_sq
  rw [h] at h2
  have h3 : ((H.d : ℕ) : H.E) = 0 := neg_eq_zero.mp (by simpa using h2.symm)
  have h4 : H.d = 0 := by exact_mod_cast h3
  exact H.hyp.2.1.ne_zero h4

