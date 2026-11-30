-- Prove2me | solution 1 for Formalism.L2.Theta.sParGap_of_isDefinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:30:41.72464+00:00
-- url     : https://prove2.me/submissions/6f1b278e-a941-42dd-b0f9-688ca9217228

import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : ThetaX D}
namespace Formalism.L2.Theta
theorem _root_.solution {V : HSp D} (hd : V.IsDefinite) (P : D.what₂.Tau → SPar) :
    ∀ τ, SParGap V.rank (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 (P τ) := by
  intro τ
  rcases hd (tauE D τ) with h | h
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inl (by rw [h])
end Formalism.L2.Theta
