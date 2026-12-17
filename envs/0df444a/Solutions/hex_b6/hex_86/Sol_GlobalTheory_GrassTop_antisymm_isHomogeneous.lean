-- Prove2me | solution 1 for GlobalTheory.GrassTop.antisymm_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:11:26.507963+00:00
-- url     : https://prove2.me/submissions/7be3735e-6180-4048-8b17-b0d3756c6d2f

import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_73.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernNeZero
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfChernClassesOfRootsEqZeroStatement
import Definitions.hex_7c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomogeneousComponentChernClassesOfRootsStatement
import Definitions.hex_e4.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRelativeTangentTopChernIsHomogeneousCmTypeStatement
import Definitions.hex_e2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHomogeneousOfMulIsHomogeneousOfNeZeroRightStatement
import Definitions.hex_06.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqFlagDegreeWeightStatement
import Definitions.hex_f7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralEqZeroOfMemRelIdealStatement
import Definitions.hex_6e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductIntegralPointClassEqOneStatement
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannProductTopDegreeEqSmulPointClassStatement
import Definitions.hex_8b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactDualLinearFormFlagDegreePointClass
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GrassTop
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
namespace GlobalTheory.GrassTop
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] {m : ι → ℕ} (P : MvPolynomial (Root m) ℝ) (d : ℕ), P.IsHomogeneous d → (antisymm P).IsHomogeneous d := by
  intro ι _ m P d h
  unfold GlobalTheory.GoodMetric.antisymm
  apply IsHomogeneous.sum
  intro w _
  have h1 := h.rename_isHomogeneous (f := fun x : Root m => (⟨x.fst, (w x.fst) x.snd⟩ : Root m))
  have h2 := (mem_homogeneousSubmodule _ _).mpr h1
  exact (mem_homogeneousSubmodule _ _).mp (Submodule.smul_of_tower_mem _ _ h2)
end GlobalTheory.GrassTop
