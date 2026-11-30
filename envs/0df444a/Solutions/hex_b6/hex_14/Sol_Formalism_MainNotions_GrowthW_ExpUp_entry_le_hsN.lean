-- Prove2me | solution 1 for Formalism.MainNotions.GrowthW.ExpUp.entry_le_hsN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:49:41.445803+00:00
-- url     : https://prove2.me/submissions/a741b6bb-c811-49a1-8955-ae5b733641e9

import Definitions.hex_4c.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper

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
theorem _root_.solution (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) : ‖A i j‖ ≤ hsN A := by
  rw [Complex.norm_def, hsN]
  apply Real.sqrt_le_sqrt
  calc Complex.normSq (A i j) ≤ ∑ j', Complex.normSq (A i j') :=
        Finset.single_le_sum (f := fun j' => Complex.normSq (A i j'))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', Complex.normSq (A i' j') :=
        Finset.single_le_sum (f := fun i' => ∑ j', Complex.normSq (A i' j'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
end Formalism.MainNotions.GrowthW.ExpUp
