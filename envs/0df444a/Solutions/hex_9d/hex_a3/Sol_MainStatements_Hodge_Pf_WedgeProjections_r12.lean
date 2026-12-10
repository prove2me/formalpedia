-- Prove2me | solution 1 for MainStatements.Hodge.Pf.WedgeProjections.r12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T13:48:51.585404+00:00
-- url     : https://prove2.me/submissions/e9820984-3ff3-43c9-9c70-65b72dc7dc53

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_ae.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianPullbackLattices_CompositeRestrictionPullInjective
import Definitions.hex_7f.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianWedgeProducts_POOne
import Theorems.hex_23.hex_1d.Thm_MainStatements_Hodge_Pf_WedgeProjections_pO_one
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_be.hex_2d.Thm_MainStatements_Hodge_Pf_AXO_pO_comp
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open MainStatements MainStatements.Hodge MainStatements.Hodge.Pf MainStatements.Hodge.Pf.WedgeProjections
variable {R : Type} [CommRing R] (A : Over (Sp R)) [GrpObj A]
namespace MainStatements.Hodge.Pf.WedgeProjections
theorem _root_.solution : AXO.pO (lift (𝟙 A) (1 : A ⟶ A)) ∘ₗ AXO.pO (snd A A) = 0 :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, ← AXO.pO_comp, lift_snd, pO_one]; rfl
end MainStatements.Hodge.Pf.WedgeProjections
