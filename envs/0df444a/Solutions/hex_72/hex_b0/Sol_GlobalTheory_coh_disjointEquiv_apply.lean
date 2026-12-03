-- Prove2me | solution 1 for GlobalTheory.coh.disjointEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:03.821179+00:00
-- url     : https://prove2.me/submissions/7e08662c-99be-461d-b8ca-bdbbcf80c76b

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
variable {X : Scheme.{u}} (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] {κ : Type w}
  {V : X.Opens} {U : κ → X.Opens}
namespace GlobalTheory
namespace coh
theorem _root_.solution (hc : ⨆ i, U i = ⊤)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) (F : X.Modules) (n : ℕ) (x : coh F n) (i : κ) :
    coh.disjointEquiv R hc hd F n x i = cohOn.res R F le_top n x := rfl
end coh
end GlobalTheory
