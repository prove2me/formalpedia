-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_tr_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:07:48.955478+00:00
-- url     : https://prove2.me/submissions/285cc6de-371b-4e99-81fc-ec954572beb9

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
include hX
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] (S T : X.Hs →L[ℂ] M)
    (h : ∀ x, S (X.tens x) = T (X.tens x)) : S = T :=
  ContinuousLinearMap.ext_on hX.2.1.2.2.1.2.2 (by rintro _ ⟨x, rfl⟩; exact h x)
end Formalism.MainNotions.LeviCoordinates
