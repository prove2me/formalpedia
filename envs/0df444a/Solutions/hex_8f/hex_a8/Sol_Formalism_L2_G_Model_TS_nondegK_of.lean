-- Prove2me | solution 1 for Formalism.L2.G.Model.TS.nondegK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:09:40.002536+00:00
-- url     : https://prove2.me/submissions/25d83edd-c622-447c-8c7d-ed4009d06b87

import Definitions.hex_c4.hex_2a.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_DualWeylIn
import Definitions.hex_f1.hex_66.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_FinalW
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_22.hex_00.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ColSums
import Definitions.hex_94.hex_97.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_ProdBlockEmbMonomial
import Definitions.hex_30.hex_96.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_FockPairingDividedAdjoint
import Definitions.hex_c9.hex_89.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_FockPairingRowAction
import Definitions.hex_de.hex_83.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_FockPairingHighestWeightProof
import Definitions.hex_fa.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_CwlApplyWordAppendSingle
import Definitions.hex_90.hex_c6.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_LowerTriangularOverField
import Definitions.hex_93.hex_a5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_TransposeWordsProofs_WeylFormNondegenerateGlobal
import Theorems.hex_87.hex_c6.Thm_Formalism_L2_G_Model_TS_tsc_applyWord_mem
import Theorems.hex_6d.hex_84.Thm_Formalism_L2_G_Model_TS_tsc_norm_ne
import Theorems.hex_06.hex_98.Thm_Formalism_L2_G_Model_TS_tsc_coeff_pair
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model Formalism.L2.G.Model.TS
open Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.INST
namespace Formalism.L2.G.Model.TS
theorem _root_.solution (hA : FockRWordAdj) (hH : FockPairingHighestWeight) (hN : HWNorm) (hC : CoeffWord) (hL : LowerTriK) :
    NondegK := by
  intro K _ _ r n hn ν hν Q hQ H
  refine (hL K K r n ν Q hQ).2 fun e he => ?_
  have hc := tsc_norm_ne hN K hn ν
  rcases tsc_coeff_pair hA hH hC hn ν hν Q hQ e he with h0 | h1
  · exact h0
  · rw [H _ (tsc_applyWord_mem ν _ _ (hwMem K r n hn ν hν))] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hc
end Formalism.L2.G.Model.TS
