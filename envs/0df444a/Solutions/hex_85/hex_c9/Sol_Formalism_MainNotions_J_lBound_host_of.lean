-- Prove2me | solution 1 for Formalism.MainNotions.J.lBound_host_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:45:00.63619+00:00
-- url     : https://prove2.me/submissions/cf746dd1-3291-4d95-9ccb-7c29ef54dd2d

import Mathlib
import Definitions.hex_62.hex_e9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLa
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_7d.hex_13.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLb
import Theorems.hex_a9.hex_98.Thm_Formalism_MainNotions_J_zetaR_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.HermitianLatticesTheory Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (h : StandardLattice.gram_det_kernel_dual_lattice D) : ∀ i : ℕ, 2 ≤ i →
    |Real.log (lValEta D.host.E i)| ≤ (D.R.f : ℝ) * Real.log (riemannZeta (i : ℂ)).re := by
  intro i hi
  rw [zetaR_eq i hi]
  exact h i hi
end Formalism.MainNotions.J
