-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_iff_isIso_5199ff52e471
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:00:17.35862+00:00
-- url     : https://prove2.me/submissions/41c8cc40-a519-42c4-b9b9-bf8f90c8227b

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_08.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_freeSec_bijective_f2d8c45104e8
import Theorems.hex_db.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_basisHom_app_freeSec_3f5d71f61750

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.Model.PullbackBasis
variable {X : Scheme.{u}}
namespace GroundTheory.Heights₂.Heights.Model.PullbackBasis
theorem _root_.solution (N : X.Modules) {W : X.Opens} (hW : ⊤ ≤ W) {n : ℕ}
    (t : Fin n → Γ(N, W)) : IsBasisOn N W t ↔ IsIso (basisHom N hW t) := by
  have comm : ∀ (V : X.Opens) (h : V ≤ W),
      (fun r : Fin n → Γ(X, V) => ∑ i, r i • (N.presheaf.map (homOfLE h).op).hom (t i)) =
        (basisHom N hW t).app V ∘ freeSec V := by
    intro V h
    funext r
    exact (basisHom_app_freeSec N hW t V r).symm
  constructor
  · intro hb
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro V
    rw [ConcreteCategory.isIso_iff_bijective]
    have := hb V (le_top.trans hW)
    rw [comm] at this
    exact (Function.Bijective.of_comp_iff _ (freeSec_bijective V)).1 this
  · intro hI V h
    rw [comm]
    exact (ConcreteCategory.bijective_of_isIso _).comp (freeSec_bijective V)
end GroundTheory.Heights₂.Heights.Model.PullbackBasis
