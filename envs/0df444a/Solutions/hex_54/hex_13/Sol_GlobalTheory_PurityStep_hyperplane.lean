-- Prove2me | solution 1 for GlobalTheory.PurityStep.hyperplane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:33:28.654487+00:00
-- url     : https://prove2.me/submissions/874337f3-c811-4af2-b4f4-18ba257b5026

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_1f.hex_ea.Def_ReciprocityTheory_CommutativeAlgebra_MaximalIdealSquares_RingKrullDimQuotientSpanSingletonAddOne
import Definitions.hex_ed.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorQuotientSmulTopOfFree
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_52.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLocaStatement
import Definitions.hex_78.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFreeOfCompleteRegularLocalStatement
import Definitions.hex_73.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthGeThreeFiniteEtalePuncturedRegularStatement
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfEtalePuncturedOfDepthPosStatement
import Definitions.hex_b5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGEQuotientMapSpanSingletonStatement
import Definitions.hex_eb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleQuotientOfEtalePuncturedStatement
import Definitions.hex_fb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleFreeOfRegularOfFreeQuotientLocalStatement
import Definitions.hex_94.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfEtalePunctured
import Theorems.hex_7d.hex_5f.Thm_GlobalTheory_PurityStep_finite_quot
import Theorems.hex_24.hex_cd.Thm_GlobalTheory_T_depth_ge_three_finite_etale_punctured_regular
import Theorems.hex_37.hex_d6.Thm_GlobalTheory_T_modDepthGE_quotient_span_of_isSMulRegular
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_T_moduleFree_of_regular_of_free_quotient_local
import Theorems.hex_6e.hex_bc.Thm_P2M_GlobalTheory_T_etale_quotient_of_etale_punctured__db87e4c1c90a
import Theorems.hex_70.hex_61.Thm_P2M_GlobalTheory_T_isSMulRegular_of_etale_punctured_of_depth_pos__a864d99f3fa6
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurityStep
namespace GlobalTheory.PurityStep
theorem _root_.solution (R : Type) [CommRing R] [IsRegularLocalRing R]
    (hc : IsAdicComplete (maximalIdeal R) R) (hd : 3 ≤ ringKrullDim R) (f : R)
    (hf : f ∈ maximalIdeal R) (hf2 : f ∉ maximalIdeal R ^ 2) [IsLocalRing (R ⧸ Ideal.span {f})]
    (hP : PurityFree (R ⧸ Ideal.span {f})) : PurityFree R := by
  intro A _ _ _ hA het
  have h3 := GlobalTheory.T.depth_ge_three_finite_etale_punctured_regular R hc hd f hf hf2 hP A hA het
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf2 (zero_mem _)
  have hreg := GlobalTheory.T.isSMulRegular_of_etale_punctured_of_depth_pos' R A (ReciprocityTheory.CA.ModDepthGE.mono (by norm_num) hA) het f hf0
  haveI := finite_quot R A f
  exact GlobalTheory.T.moduleFree_of_regular_of_free_quotient_local R A f hf hreg (hP _ (GlobalTheory.T.modDepthGE_quotient_span_of_isSMulRegular R A f hf hreg 2 h3) (GlobalTheory.T.etale_quotient_of_etale_punctured' R A f het))
end GlobalTheory.PurityStep
