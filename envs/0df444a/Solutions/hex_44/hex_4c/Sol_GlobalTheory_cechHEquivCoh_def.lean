-- Prove2me | solution 1 for GlobalTheory.cechHEquivCoh_def
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:35:37.313391+00:00
-- url     : https://prove2.me/submissions/eb680a59-79f2-4b7c-b2e4-17f8f42bf1b4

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
namespace GlobalTheory
theorem _root_.solution (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    cechHEquivCoh R hc hU F n =
      cechHEquivCohOn R hc.ge (cechAcyclicMod_top_of_isAffineOpen hU F) n := rfl
end GlobalTheory
