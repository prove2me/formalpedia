-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.eW_comm
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T08:53:49.778308+00:00
-- url     : https://prove2.me/submissions/46026987-b6cf-487c-aebf-951aa2e8f727

import Definitions.hex_c7.hex_3c.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementD
import Definitions.hex_04.hex_7d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_RaisingKeepsEarlyLetters
import Definitions.hex_07.hex_42.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_Sl2RaisePowSuccLowerApplyEq
import Definitions.hex_bb.hex_2d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_EArith
import Definitions.hex_3a.hex_2a.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_TypesLELeYcondC
import Definitions.hex_a9.hex_a1.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_OmegaInjectiveHolds
import Theorems.hex_cd.hex_75.Thm_Formalism_CountingSumsFrames_glAct_mem
import Theorems.hex_c7.hex_e8.Thm_Formalism_GM_FockB_mulLeftX_mem
import Theorems.hex_d7.hex_a6.Thm_Formalism_GM_FockB_ops_commute
import Theorems.hex_5d.hex_c2.Thm_Formalism_GM_FockB_pderiv_mem
import Theorems.hex_5a.hex_cf.Thm_Formalism_InvariantFactorPaths_L4_disj_last
import Theorems.hex_3a.hex_89.Thm_Formalism_InvariantFactorPaths_L4_last_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {K r : ℕ}
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution (LL : Letters (K + 1)) (s t a b : Fin r) :
    Commute (glAct p LL K a b : Module.End ℚ_[p] (MvPolynomial (Fin (K + 1) × Fin r) ℚ_[p])) (eW p K s t) := by
  refine (FockB.ops_commute disj_last ?_ (glAct_mem LL K a b)).symm
  unfold eW
  rw [← Module.End.mul_eq_comp]
  exact mul_mem (FockB.mulLeftX_mem (last_mem s)) (FockB.pderiv_mem (last_mem t))
end Formalism.InvariantFactorPaths.L4
