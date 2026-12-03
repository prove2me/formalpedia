-- Prove2me | solution 1 for GlobalTheory.cechModulesFunctor_shortExact_of_isAffineOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:35:45.073288+00:00
-- url     : https://prove2.me/submissions/67ea3ad5-105d-4cb4-9bcc-9d954b9fafbe

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} {ι : Type} {V : X.Opens} {U : ι → X.Opens}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] [LinearOrder ι] [Finite ι]
  (hc : ⨆ i, U i = ⊤) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (⨅ i ∈ s, U i))
omit [Finite ι]
include hU
namespace GlobalTheory
theorem _root_.solution {S : ShortComplex X.Modules}
    (hS : S.ShortExact) [S.X₁.IsQuasicoherent] :
    (S.map (cechModulesFunctor R ⊤ U)).ShortExact :=
  cechModulesFunctor_shortExact_of_acyclic R hS (cechAcyclicMod_top_of_isAffineOpen hU _)
end GlobalTheory
