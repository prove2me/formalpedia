-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_faithful_pullback_of_isIso_890073f52725
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:37:21.409134+00:00
-- url     : https://prove2.me/submissions/762fd6e6-2e0e-40d4-aa40-baa154969bf8

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable {A B C D : Scheme.{0}}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
theorem _root_.solution (ψ : A ⟶ B) [IsIso ψ] :
    (Scheme.Modules.pullback ψ).Faithful :=
  Functor.Faithful.of_comp_iso (G := Scheme.Modules.pullback (inv ψ))
    ((Scheme.Modules.pullbackComp (inv ψ) ψ) ≪≫
      Scheme.Modules.pullbackCongr (IsIso.inv_hom_id ψ) ≪≫ Scheme.Modules.pullbackId B)
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
