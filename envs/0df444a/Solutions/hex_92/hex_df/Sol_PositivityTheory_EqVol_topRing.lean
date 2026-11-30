-- Prove2me | solution 1 for PositivityTheory.EqVol.topRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:02:58.155785+00:00
-- url     : https://prove2.me/submissions/4252ab08-db15-44b9-9393-98d629e806e9

import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RelIndexNeZeroOfIsCompactOfRelOpen
import Definitions.hex_36.hex_09.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_Master
import Definitions.hex_5e.hex_a1.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_InclAdInjective
import Theorems.hex_ec.hex_18.Thm_GroundTheory_Global_t2Space_finiteAdeleRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
namespace PositivityTheory.EqVol
theorem _root_.solution : TopRing := by
  intro F E _ _ _ _ _
  have hm : IsModuleTopology (FiniteAdeleRing (𝓞 F) F) (Adf F E) := ⟨rfl⟩
  have := GroundTheory.Global.t2Space_finiteAdeleRing F
  refine ⟨IsModuleTopology.isTopologicalRing (FiniteAdeleRing (𝓞 F) F) (Adf F E), ?_, fun c => ?_⟩
  · let b := Algebra.TensorProduct.basis (FiniteAdeleRing (𝓞 F) F) (Module.finBasis F E)
    exact T2Space.of_injective_continuous b.equivFun.injective
      (IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap)
  · have := IsModuleTopology.isTopologicalRing (FiniteAdeleRing (𝓞 F) F) (Adf F E)
    exact IsModuleTopology.continuous_of_linearMap
      (Algebra.TensorProduct.map (AlgHom.id (FiniteAdeleRing (𝓞 F) F) (FiniteAdeleRing (𝓞 F) F))
        c.toAlgHom).toLinearMap
end PositivityTheory.EqVol
