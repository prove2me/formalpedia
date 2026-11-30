-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_lam_allGaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:47:33.14477+00:00
-- url     : https://prove2.me/submissions/0be1f669-e839-4feb-a4ba-17886432ac00

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_42.hex_ca.Thm_Formalism_MainNotions_S_Inh_amp_lam_gap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (k r N M : ℕ) (g : ℝ) (hg : g ≤ N) : AllGaps (amp_lam k r N M) g := by
  intro s s' hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h3 := amp_lam_gap k r N M s s' h
    exact le_trans hg (le_trans h3 (le_abs_self _))
  · have h3 := amp_lam_gap k r N M s' s h
    rw [abs_sub_comm]
    exact le_trans hg (le_trans h3 (le_abs_self _))
end Formalism.MainNotions.S.Inh
