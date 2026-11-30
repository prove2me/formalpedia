-- Prove2me | solution 1 for PositivityTheory.Xgf.EigenspaceComposition.comp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:42.047843+00:00
-- url     : https://prove2.me/submissions/308703b7-77b2-4c7e-9d36-288710d54438

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_FrameBCLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.EigenspaceComposition
open GlobalTheory.CompanionTheory.Ar
variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') {N : ℕ} {O : Type} [CommRing O]
  (ρ : O →+* Module.End F (Fin N → F)) (ρ' : O →+* Module.End F' (Fin N → F')) (τ : O →+* F)
namespace PositivityTheory.Xgf.EigenspaceComposition
theorem _root_.solution (c : F) (w : Fin N → F) : f ∘ (c • w) = f c • (f ∘ w) := by
  funext i; simp
end PositivityTheory.Xgf.EigenspaceComposition
