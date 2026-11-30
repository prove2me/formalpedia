-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.pairMeas_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:09:16.888124+00:00
-- url     : https://prove2.me/submissions/a7d2e458-10d4-41a8-9056-d1d7a5b45b09

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Theorems.hex_24.hex_c9.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_sFinite_haarLie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (L L₁ : LocBessel k r) (hW : L₁.μW = L.μW.map (cjT k r κ τ))
    (hW' : L₁.μW' = L.μW'.map (cjT k r κ τ)) (hN : L₁.μN = L.μN.map (cjT k r κ τ)) :
    pairMeas L₁ = (pairMeas L).map (phiP k r κ τ) := by
  have := L.hμW.1.1
  have := L.hμW'.1.1
  have : SFinite L.μN := sFinite_haarLie _ _
  unfold pairMeas
  rw [hW, hW', hN, Measure.map_prod_map _ _ measurable_cjT measurable_cjT,
    Measure.map_prod_map _ _ measurable_cjT measurable_cjT,
    Measure.map_prod_map _ _ (measurable_cjT.prodMap measurable_cjT) (measurable_cjT.prodMap measurable_cjT)]
  rfl
end Formalism.MainNotions.FrameBoundFromBesselTorus
