-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.Fz_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:02:09.939171+00:00
-- url     : https://prove2.me/submissions/d6337a1a-5735-47c6-8678-d3a2d64db5ea

import Definitions.hex_39.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
import Definitions.hex_71.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCHerg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution (Y : Finset H) (κ : H → H → ℂ) (D : Fin f → H → H → ℂ → ℂ)
    (hDi : ∀ v, ∀ h ∈ Y, ∀ h' ∈ Y, Integrable (D v h h')) : Integrable (Fz Y κ D) := by
  unfold Fz
  refine integrable_finsetSum _ fun h hh => integrable_finsetSum _ fun h' hh' => ?_
  exact (Integrable.fintype_prod (f := fun v => D v h h') fun v => hDi v h hh h' hh').const_mul _
end Formalism.FourierDecayAlt.P.PBC
