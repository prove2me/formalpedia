-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD.F5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:57:05.895036+00:00
-- url     : https://prove2.me/submissions/33402d94-1bc5-42b6-87a4-0ed4e49dcb97

import Mathlib
import Definitions.hex_73.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRa
import Definitions.hex_34.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolIdxK
import Definitions.hex_6f.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_BaseLatticeLe
import Definitions.hex_d9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_EmbVHomInjective
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_12.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FinrankSpanLb
import Definitions.hex_74.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRb
import Theorems.hex_18.hex_86.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_star_memDv
import Theorems.hex_e9.hex_32.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_Lsharp
import Theorems.hex_f9.hex_55.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_herm_swap
import Theorems.hex_c1.hex_d5.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_F4
import Theorems.hex_96.hex_26.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_coe_different
import Theorems.hex_92.hex_fa.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_Dv_ne
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
theorem _root_.solution : (differentIdeal ℤ (𝓞 D.host.E)) • Ldual X ≤ X.Lb := by
  rw [Submodule.smul_le]
  intro δ hδ x hx
  refine Lsharp X ?_ fun y hy => ?_
  · have : δ • x = (δ : D.host.E) • x := (algebraMap_smul D.host.E δ x).symm
    rw [this]; exact (Wb X).smul_mem _ hx.1
  · have h1 : star ((VS D).hT x y) ∈ Dv D := star_memDv (F4 X hx hy)
    have h2 : (δ : D.host.E) ∈ (Dv D)⁻¹ := by
      rw [← coe_different]; exact (FractionalIdeal.mem_coeIdeal _).2 ⟨δ, hδ, rfl⟩
    have h3 := FractionalIdeal.mul_mem_mul h2 h1
    rw [inv_mul_cancel₀ (Dv_ne (D := D))] at h3
    obtain ⟨o, ho⟩ := (FractionalIdeal.mem_one_iff _).1 h3
    refine ⟨o, ?_⟩
    rw [← algebraMap_smul D.host.E δ x, LinearMap.map_smul, herm_swap]
    exact ho
end Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
