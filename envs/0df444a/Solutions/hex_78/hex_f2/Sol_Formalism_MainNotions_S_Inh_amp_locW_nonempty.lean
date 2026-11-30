-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_locW_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:34:15.226165+00:00
-- url     : https://prove2.me/submissions/5902996e-8734-4aa5-9c5c-e4e3120f4b6c

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton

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
theorem _root_.solution (k r : ℕ) : Nonempty (LocW k r) := by
  exact ⟨{ Wp := ℂ, Wq := ℂ, π := (fun _ => 0), π' := (fun _ => 0), z := 0, z' := 0, μG := 0, μW := 0, μW' := 0, μN := 0, νS := 0, νS' := 0 }⟩
end Formalism.MainNotions.S.Inh
