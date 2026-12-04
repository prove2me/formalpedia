-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_unit_hom_ext_ae432e4515ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:00:21.056916+00:00
-- url     : https://prove2.me/submissions/58acb535-a8e8-4e4c-9c2b-7ad21e50c824

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_f5.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_eq_homOfSection_bcacf5c0973f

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
theorem _root_.solution {N : X.Modules} {φ ψ : structureModule X ⟶ N} {W : X.Opens} (hW : ⊤ ≤ W)
    (h : φ.app W (unitFn W 1) = ψ.app W (unitFn W 1)) : φ = ψ := by
  rw [eq_homOfSection φ hW, eq_homOfSection ψ hW, h]
end GroundTheory.Heights₂.Heights.Model.PullbackBasis
