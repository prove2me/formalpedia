-- Prove2me | solution 1 for GlobalTheory.EZ.Acyc.idC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:02:41.735184+00:00
-- url     : https://prove2.me/submissions/b7aeb954-8b78-4982-807a-0d3c88116a84

import Mathlib
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTotalBiChains
import Definitions.hex_ed.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwOCommD
import Definitions.hex_e6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BisimplicialOperatorChainsAcyclicPositiveDegree
import Theorems.hex_a5.hex_df.Thm_GlobalTheory_EZ_Acyc_bisimplicialChainConeFirstIndex_operatorOfSimplexMaps
import Theorems.hex_4a.hex_07.Thm_GlobalTheory_EZ_Acyc_bisimplicialChainConeSecondIndex_operatorOfSimplexMaps
import Theorems.hex_ab.hex_cd.Thm_GlobalTheory_EZ_Acyc_hom_induct
import Theorems.hex_90.hex_fc.Thm_P2M_GlobalTheory_EZ_Acyc_idc_self__632859f476f4
import Theorems.hex_e9.hex_c4.Thm_GlobalTheory_EZ_Acyc_simplexClampedFaceHom_zero_comp_simplexConeMap
import Theorems.hex_aa.hex_c6.Thm_GlobalTheory_EZ_Acyc_faceSucc_cone
import Theorems.hex_39.hex_98.Thm_GlobalTheory_EZ_Acyc_simplexClampedFaceHom_one_comp_simplexConeMap_zero
import Theorems.hex_2b.hex_f7.Thm_GlobalTheory_EZ_Acyc_face_zero_cone_identity
import Theorems.hex_67.hex_c3.Thm_GlobalTheory_EZ_Acyc_bisimplicialTotalDifferentialOperator_one_zero_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits Opposite AlgebraicTopology GlobalTheory.EZ
noncomputable section
open GlobalTheory GlobalTheory.EZ GlobalTheory.EZ.Acyc
open GlobalTheory.EZ.AWChain
namespace GlobalTheory.EZ.Acyc
theorem _root_.solution {a b q : ℕ} (f : bo a b ⟶ bo 0 (q + 1)) :
    H1 f ≫ dT 1 (q + 1) 0 (q + 1) + H2 f ≫ dT 0 (q + 1 + 1) 0 (q + 1) = f - H2 (f ≫ dT 0 (q + 1) 0 q) := by
  refine hom_induct (fun f => H1 f ≫ dT 1 (q + 1) 0 (q + 1) + H2 f ≫ dT 0 (q + 1 + 1) 0 (q + 1) =
    f - H2 (f ≫ dT 0 (q + 1) 0 q)) ?_ ?_ ?_ ?_ f
  · simp
  · intro f g hf hg
    simp only [map_add, Preadditive.add_comp] at hf hg ⊢
    rw [show H1 f ≫ dT 1 (q + 1) 0 (q + 1) + H1 g ≫ dT 1 (q + 1) 0 (q + 1) +
      (H2 f ≫ dT 0 (q + 1 + 1) 0 (q + 1) + H2 g ≫ dT 0 (q + 1 + 1) 0 (q + 1)) =
      (H1 f ≫ dT 1 (q + 1) 0 (q + 1) + H2 f ≫ dT 0 (q + 1 + 1) 0 (q + 1)) +
      (H1 g ≫ dT 1 (q + 1) 0 (q + 1) + H2 g ≫ dT 0 (q + 1 + 1) 0 (q + 1)) by abel, hf, hg]
    abel
  · intro r f hf
    simp only [map_zsmul, Preadditive.zsmul_comp, ← smul_add, hf, smul_sub]
  · intro α β
    rw [bisimplicialChainConeFirstIndex_operatorOfSimplexMaps, bisimplicialChainConeSecondIndex_operatorOfSimplexMaps, bisimplicialTotalDifferentialOperator_one_zero_eq_sum, dT_v 0 (q + 1), dT_v 0 q]
    simp only [Preadditive.comp_sum, Preadditive.comp_zsmul, bop_comp, map_sum, map_zsmul, bisimplicialChainConeSecondIndex_operatorOfSimplexMaps]
    rw [Finset.sum_range_succ' _ (q + 1 + 1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, face_zero_cone_identity, simplexClampedFaceHom_one_comp_simplexConeMap_zero, simplexClampedFaceHom_zero_comp_simplexConeMap,
      faceSucc_cone, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib, pow_zero, one_smul, idc_self',
      Category.id_comp, smul_neg]
    abel
end GlobalTheory.EZ.Acyc
