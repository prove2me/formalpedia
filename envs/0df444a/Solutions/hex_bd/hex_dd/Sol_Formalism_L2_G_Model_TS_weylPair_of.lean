-- Prove2me | solution 1 for Formalism.L2.G.Model.TS.weylPair_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:30:00.615658+00:00
-- url     : https://prove2.me/submissions/a54e2af4-f91e-4a3f-9097-fb460d5364d8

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
import Theorems.hex_9e.hex_f6.Thm_Formalism_L2_G_Model_TS_tsc_zero_left
import Theorems.hex_02.hex_e0.Thm_Formalism_L2_G_Model_TS_tsc_toK_apply
import Theorems.hex_99.hex_dc.Thm_Formalism_L2_G_Model_TS_tsc_map_smul
import Theorems.hex_40.hex_1f.Thm_Formalism_L2_G_Model_TS_tsc_eval_map
import Theorems.hex_a5.hex_6e.Thm_Formalism_L2_G_Model_TS_tsc_word_pair
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_48.hex_23.Thm_Formalism_GradedWeylDivisibility_lclosedeq_applyWord_map
import Theorems.hex_f8.hex_a4.Thm_Formalism_GradedWeylDivisibility_lclosedeq_hw_map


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
theorem _root_.solution (hB : FockRBilin) (hA : FockRWordAdj) (hH : FockPairingHighestWeight) : WeylPair := by
  intro O K _ _ _ _ _ _ r n hn ν hν P hP Q hQ
  obtain ⟨P0, hP0, rfl⟩ := hP
  obtain ⟨Q0, hQ0, rfl⟩ := hQ
  rw [tsc_toK_apply, tsc_toK_apply]
  have hQK : map (algebraMap O K) Q0 ∈ dualWeyl K r n ν := dualWeylMap O K _ r n ν Q0 hQ0
  have hP1 : P0 ∈ Submodule.span O (Set.range fun w : List (Fin r × Fin r × ℕ) => applyWord O w (hw O hn ν)) := hP0
  clear hP0
  induction hP1 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    refine ⟨eval (idFrame O r n) (applyWord O (transposeWord w) Q0), ?_⟩
    rw [← lclosedeq_applyWord_map, lclosedeq_hw_map, tsc_word_pair hA hH hn ν hν w _ hQK,
      lclosedeq_applyWord_map, tsc_eval_map]
  | zero => exact ⟨0, by rw [map_zero, map_zero, tsc_zero_left hB, zero_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, tsc_add_left hB, ha, hb, map_add, add_mul]⟩
  | smul a x _ hx =>
    obtain ⟨z, hz⟩ := hx
    exact ⟨a * z, by rw [tsc_map_smul, tsc_smul_left hB, hz, map_mul, mul_assoc]⟩
end Formalism.L2.G.Model.TS
