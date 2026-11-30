-- Prove2me | solution 1 for PositivityTheory.Xgf.EigenspaceComposition.linIndep_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:49.287083+00:00
-- url     : https://prove2.me/submissions/467a51cc-5e3f-40fe-9ed3-6a73fd14cdb2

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
variable {f ρ ρ' τ}
namespace PositivityTheory.Xgf.EigenspaceComposition
theorem _root_.solution {ι ι' : Type} [Finite ι'] (u : ι → ι' → F) :
    LinearIndependent F' (fun k => f ∘ u k) ↔ LinearIndependent F u := by
  letI : Algebra F F' := f.toAlgebra
  exact linearIndependent_algebraMap_comp_iff
end PositivityTheory.Xgf.EigenspaceComposition
