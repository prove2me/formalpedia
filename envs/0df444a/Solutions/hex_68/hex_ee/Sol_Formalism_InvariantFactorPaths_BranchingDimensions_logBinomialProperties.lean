-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.BranchingDimensions.logBinomialProperties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T00:54:20.843999+00:00
-- url     : https://prove2.me/submissions/d1c80d6c-fa32-49ac-8637-4ee9d624dc8f

import Definitions.hex_2f.hex_c2.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_StatementT
import Definitions.hex_cb.hex_54.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_VandermondeRankEstimates_LogBinomialProperties
import Theorems.hex_29.hex_9a.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_fT_zero
import Theorems.hex_09.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_fT_nat
import Theorems.hex_59.hex_3e.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_fT_hasDerivAt
import Theorems.hex_8b.hex_63.Thm_P2M_Formalism_InvariantFactorPaths_BranchingDimensions_fT__anti_c3dd9c16a389
import Theorems.hex_e1.hex_27.Thm_P2M_Formalism_InvariantFactorPaths_BranchingDimensions_fT__lower_0adb6efea0e8
import Theorems.hex_7f.hex_27.Thm_P2M_Formalism_InvariantFactorPaths_BranchingDimensions_fT__upper_3321829bdfec
import Theorems.hex_51.hex_22.Thm_P2M_Formalism_InvariantFactorPaths_BranchingDimensions_fT__pos_68c1bbd5fc8b
import Theorems.hex_b7.hex_19.Thm_P2M_Formalism_InvariantFactorPaths_BranchingDimensions_fT__lower2_d91edae1b020
import Theorems.hex_99.hex_df.Thm_P2M_Formalism_InvariantFactorPaths_BranchingDimensions_fT__half_e845f6006a1c
import Theorems.hex_77.hex_9f.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_fT_concave

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.BranchingDimensions
open Letters
namespace Formalism.InvariantFactorPaths.BranchingDimensions
theorem _root_.solution : LogBinomialProperties := by
  intro k'
  exact ⟨fT_zero k', fT_nat k', fT_hasDerivAt k', fT'_pos k', fT'_anti k',
    fun y hy _ => ⟨fT'_lower k' y hy, fT'_upper k' y hy⟩, fT'_lower2 k', fT'_half k', fT_concave k'⟩
end Formalism.InvariantFactorPaths.BranchingDimensions
