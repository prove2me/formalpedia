-- Prove2me | solution 1 for UpperTheory.V.Pa.cohLim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:55:49.494534+00:00
-- url     : https://prove2.me/submissions/e5e4f134-0891-40ce-ba35-5d518aad060a

import Definitions.hex_28.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_TaylorWilesFirstConditionAtLimitOfGroupCondition
import Definitions.hex_dc.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_TaylorWilesSecondConditionAtLimitOfGroupConditio
import Definitions.hex_d5.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_FirstCohomologyBoundOfBoundaryBound
import Definitions.hex_30.hex_d1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondCohomologyBoundOfBoundaryBound
import Definitions.hex_9c.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_KoszulThreeOfDet
import Definitions.hex_65.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_SubgroupQuot
import Definitions.hex_ed.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_AutomorphicDetection_CohLim
import Theorems.hex_47.hex_cf.Thm_UpperTheory_V_AlgebraTools_TopFG_subgroup_quot
import Theorems.hex_62.hex_10.Thm_UpperTheory_V_AlgebraTools_topGen_iff
import Theorems.hex_a6.hex_10.Thm_UpperTheory_V_Pa_firstCohomologyBound_of_boundaryBound
import Theorems.hex_d4.hex_b7.Thm_UpperTheory_V_Pa_koszulThree_of_det
import Theorems.hex_3c.hex_c7.Thm_UpperTheory_V_Pa_secondCohomologyBound_of_boundaryBound
import Theorems.hex_8a.hex_5b.Thm_UpperTheory_V_Pa_taylorWiles_first_condition_at_limit_of_group_condition
import Theorems.hex_60.hex_62.Thm_UpperTheory_V_Pa_taylorWiles_second_condition_at_limit_of_group_condition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution : CohLim := by
  intro l _ L G0 T Λ n x k al D0 _ hT he h1 h2
  have hPh : TopFG Λ.Ph := by
    obtain ⟨s, hs⟩ := Λ.fg
    exact ⟨s, s.finite_toSet, (topGen_iff _).2 hs⟩
  have hG : TopFG Λ.G.Γ := (TopFG.subgroup_quot Λ.Ph hPh).2 _ Λ.πo Λ.πo_cont Λ.πo_surj
  exact ⟨firstCohomologyBound_of_boundaryBound l L _ _ Λ.h n x k D0 hG (taylorWiles_first_condition_at_limit_of_group_condition l L G0 T Λ n x k D0 h1), secondCohomologyBound_of_boundaryBound l L _ _ Λ.h n x k hG (taylorWiles_second_condition_at_limit_of_group_condition l L G0 T Λ n x k h2),
    koszulThree_of_det l L G0 T Λ n x k al hT he⟩
end UpperTheory.V.Pa
