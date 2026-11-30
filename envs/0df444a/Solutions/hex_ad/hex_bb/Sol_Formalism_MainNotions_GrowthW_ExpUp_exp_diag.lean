-- Prove2me | solution 1 for Formalism.MainNotions.GrowthW.ExpUp.exp_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:01:07.570051+00:00
-- url     : https://prove2.me/submissions/6a1e6018-0a45-4f17-8d0e-40954a8499cf

import Definitions.hex_4c.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
import Theorems.hex_8d.hex_94.Thm_Formalism_MainNotions_GrowthW_ExpUp_pow_entry_zero
import Theorems.hex_56.hex_09.Thm_Formalism_MainNotions_GrowthW_ExpUp_exp_entry_peel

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
theorem _root_.solution {X : Matrix (Fin m) (Fin m) ℂ} (hX : SUpper X) (i : Fin m) :
    (NormedSpace.exp X) i i = 1 := by
  rw [exp_entry_peel hX, Finset.sum_eq_zero (fun q _ => by
    rw [pow_entry_zero hX (q + 1 + 1) i i (by omega), mul_zero]), hX i i le_rfl, Matrix.one_apply_eq,
    zero_add, zero_add]
end Formalism.MainNotions.GrowthW.ExpUp
