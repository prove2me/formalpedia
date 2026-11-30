-- Prove2me | solution 1 for Formalism.MainNotions.GrowthW.ExpUp.one_le_hsN_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:29.575694+00:00
-- url     : https://prove2.me/submissions/9d464fee-c5a6-4043-b837-cd0d857a7bd8

import Definitions.hex_4c.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
import Theorems.hex_ad.hex_bb.Thm_Formalism_MainNotions_GrowthW_ExpUp_exp_diag
import Theorems.hex_b6.hex_14.Thm_Formalism_MainNotions_GrowthW_ExpUp_entry_le_hsN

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
open Formalism Formalism.MainNotions Formalism.MainNotions.GrowthW Formalism.MainNotions.GrowthW.ExpUp
open Formalism.MainNotions.GrowthW
variable {m : ℕ}
namespace Formalism.MainNotions.GrowthW.ExpUp
theorem _root_.solution (hm : 0 < m) {X : Matrix (Fin m) (Fin m) ℂ} (hX : SUpper X) :
    1 ≤ hsN (NormedSpace.exp X) := by
  have h := entry_le_hsN (NormedSpace.exp X) ⟨0, hm⟩ ⟨0, hm⟩
  rw [exp_diag hX, norm_one] at h
  exact h
end Formalism.MainNotions.GrowthW.ExpUp
