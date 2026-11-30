-- Prove2me | solution 1 for Formalism.L2.G.Model.TS.formCoreG_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:05:19.079119+00:00
-- url     : https://prove2.me/submissions/49666e01-6bd7-43b7-a104-40bfe30d96de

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
import Theorems.hex_02.hex_e0.Thm_Formalism_L2_G_Model_TS_tsc_toK_apply
import Theorems.hex_99.hex_dc.Thm_Formalism_L2_G_Model_TS_tsc_map_smul
import Theorems.hex_6d.hex_84.Thm_Formalism_L2_G_Model_TS_tsc_norm_ne
import Theorems.hex_91.hex_f9.Thm_Formalism_L2_G_Model_TS_tscForm_apply
import Theorems.hex_45.hex_43.Thm_Formalism_L2_G_Model_TS_tsc_range_iff
import Theorems.hex_b8.hex_d1.Thm_Formalism_L2_G_Model_TS_tsc_zero_weight
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual
import Theorems.hex_df.hex_b2.Thm_Formalism_InvariantFactorPaths_INST_Top_sandwichLocal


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
theorem _root_.solution (hB : FockRBilin) (hR : FockRRowAct) (hN : HWNorm) (hW : WeylPair) (hD : DualWeylIn)
    (hG : NondegK) : FormCoreG := by
  intro p _ O K _ _ _ _ _ _ _ hp r n hn ν hν
  have hc := tsc_norm_ne hN K hn ν
  refine ⟨tscForm hB (fockR (hw K hn ν) (hw K hn ν)), ?_, ?_, ?_, ?_, ?_⟩
  · intro g P Q
    rw [tscForm_apply, tscForm_apply, hR K r n g P Q]
  · intro Q hQ H
    refine hG K r n hn ν hν Q hQ fun P hP => ?_
    have h := H P hP
    rw [tscForm_apply] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hc)
  · intro Q hQ H
    refine hD O K r n hn ν hν Q hQ fun P hP => ?_
    have h := H P (Submodule.map_mono (weylLeDual O r n hn ν hν) hP)
    rw [tscForm_apply] at h
    exact (tsc_range_iff hc _).1 h
  · intro l hl Q hQ P hP
    obtain ⟨Q0, hQ0, rfl⟩ := hQ
    have hs := (Top.sandwichLocal p r n hn ν hν l hl O hp).1 Q0 hQ0
    have he : ((p : K) ^ sExp p r l) • toK O K Q0 = toK O K (((p : O) ^ sExp p r l) • Q0) := by
      rw [tsc_toK_apply, tsc_toK_apply, tsc_map_smul, map_pow, map_natCast]
    rw [tscForm_apply, he, tsc_symm hB P]
    exact (tsc_range_iff hc _).2 (hW O K r n hn ν hν _ (Submodule.mem_map_of_mem hs) P hP)
  · intro h0 Q hQ P hP
    rw [tscForm_apply]
    exact (tsc_range_iff hc _).2
      (hW O K r n hn ν hν P (Submodule.map_mono (tsc_zero_weight hn ν h0) hP) Q hQ)
end Formalism.L2.G.Model.TS
