-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_pull_of_top_41a646ee35b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:38:01.91442+00:00
-- url     : https://prove2.me/submissions/19588f1d-a427-4b9f-af06-3dd692347ec5

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_a5.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_isBasisOn_pull_top_e57dfa52c8d9
import Theorems.hex_06.hex_4f.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_bijective
import Theorems.hex_bb.hex_85.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp
import Theorems.hex_f9.hex_39.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp_hom
import Theorems.hex_bf.hex_34.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_res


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
variable {S T Y Z : Scheme.{u}}
open GroundTheory.Arith.Etale (pullbackUnitApp pullbackUnitApp_res pullbackUnitApp_comp
  pullbackUnitApp_comp_hom pullbackUnitApp_bijective)
namespace GroundTheory.Heights₂.Heights.Model.PullbackBasis
theorem _root_.solution (g : T ⟶ Z) (M : Z.Modules) {W : Z.Opens} (hW : ⊤ ≤ W) {n : ℕ}
    (s : Fin n → Γ(M, W)) (hs : IsBasisOn M W s) :
    IsBasisOn ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ W)
      (fun i => pullSectionOn g M W (s i)) := by
  obtain rfl : W = ⊤ := top_le_iff.mp hW
  exact isBasisOn_pull_top g M s hs
end GroundTheory.Heights₂.Heights.Model.PullbackBasis
