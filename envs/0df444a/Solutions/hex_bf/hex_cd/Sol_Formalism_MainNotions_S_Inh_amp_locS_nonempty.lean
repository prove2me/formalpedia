-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_locS_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:40:33.87739+00:00
-- url     : https://prove2.me/submissions/a54964e2-5551-4499-934b-1e6a8a6cf48e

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
theorem _root_.solution {k r : ℕ} (W : LocW k r) : Nonempty (LocS W) := by
  letI : NormedAddCommGroup W.Wp := W.p1
  letI : NormedAddCommGroup W.Wq := W.q1
  exact ⟨{ H := ℂ, σ := fun _ => 0, B := fun _ => 0, B' := fun _ => 0, v0 := 0, cN := 0, deg := 0 }⟩
end Formalism.MainNotions.S.Inh
