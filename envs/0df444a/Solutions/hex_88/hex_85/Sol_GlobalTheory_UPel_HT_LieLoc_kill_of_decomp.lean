-- Prove2me | solution 1 for GlobalTheory.UPel.HT.LieLoc.kill_of_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:15:44.916958+00:00
-- url     : https://prove2.me/submissions/52d3013d-8c4c-4667-9186-5f274f35b70d

import Mathlib
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankAt
import Definitions.hex_5f.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeA
import Definitions.hex_66.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberMorphismEqOfLocal
import Definitions.hex_f1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionOfBasicOpenCover
import Theorems.hex_2f.hex_6a.Thm_GlobalTheory_UPel_HT_LieLoc_lam_gen_apply
import Theorems.hex_ad.hex_15.Thm_GlobalTheory_UPel_HT_LieLoc_lam_prod_gen
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieLoc
open scoped TensorProduct
variable {R' O M : Type} [CommRing R'] [CommRing O] [AddCommGroup M] [Module R' M]
  (μ : O →+* Module.End R' M)
namespace GlobalTheory.UPel.HT.LieLoc
theorem _root_.solution {a : ℕ} (τ : Fin a → O →+* R') (v : M) (w : Fin a → M)
    (hw : ∀ i c, μ c (w i) = τ i c • w i) (hv : v = ∑ i, w i) (c : Fin a → O) :
    (List.ofFn fun i => μ (c i) - algebraMap R' _ (τ i (c i))).prod v = 0 := by
  classical
  rw [← lam_prod_gen, hv, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), map_mul, Module.End.mul_apply, lam_gen_apply, hw,
    sub_self, map_zero]
end GlobalTheory.UPel.HT.LieLoc
