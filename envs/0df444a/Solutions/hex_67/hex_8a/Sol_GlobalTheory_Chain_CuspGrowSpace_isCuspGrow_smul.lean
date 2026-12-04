-- Prove2me | solution 1 for GlobalTheory.Chain.CuspGrowSpace.isCuspGrow_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:57.807737+00:00
-- url     : https://prove2.me/submissions/59cf79d9-a917-44b0-a39b-f1fb14f6d523

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_59.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCuspGrowOfMemSpan
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_49.hex_78.Thm_GlobalTheory_MultMem_isCuspFun_smul
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_db.hex_0d.Thm_GlobalTheory_Size_growthSize_smul
import Theorems.hex_1c.hex_85.Thm_GlobalTheory_Size_unifModGrowth_iff
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory.Chain.IoLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.CuspGrowSpace
variable {D : D7} {θ : InfFam D} {V : HSp D} {φ ψ : GA D V → ℂ}
namespace GlobalTheory.Chain.CuspGrowSpace
theorem _root_.solution (z : ℂ) (h : IsCuspGrow θ V φ) : IsCuspGrow θ V (z • φ) := by
  obtain ⟨a, s, c, g⟩ := h
  refine ⟨⟨fun γ hγ g => by rw [Pi.smul_apply, Pi.smul_apply, a.left γ hγ], ?_, a.cont.const_smul z⟩,
    Submodule.smul_mem _ z s, GlobalTheory.MultMem.isCuspFun_smul z c, ?_⟩
  · obtain ⟨U, hU, e⟩ := a.level
    exact ⟨U, hU, fun k hk hf g => by rw [Pi.smul_apply, Pi.smul_apply, e k hk hf]⟩
  · obtain ⟨N, hN⟩ := GlobalTheory.Size.unifModGrowth_iff.1 g
    refine GlobalTheory.Size.unifModGrowth_iff.2 ⟨N, fun l hl => ?_⟩
    rw [(GlobalTheory.Size.linOnSm_rWord hl).smul, GlobalTheory.Size.growthSize_smul]
    exact ENNReal.mul_ne_top enorm_ne_top (hN l hl)
end GlobalTheory.Chain.CuspGrowSpace
