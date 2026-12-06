-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.G8.Fin.unitAE_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:48:01.604988+00:00
-- url     : https://prove2.me/submissions/4257e5d7-006a-4228-8ed2-d0f2b513f911

import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertIntegralTwistedConjugatesTwistedCentralizer
import Definitions.hex_cf.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjEtaleMemCentralizerMulIntegralGL
import Definitions.hex_2d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaxCompactGLOfCommuteEtaleCharpolyBounded
import Definitions.hex_df.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyPcRatFMem
import Definitions.hex_e7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyBezoutSeparableDerivativeAdicIntegers
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_PUnitAE
import Theorems.hex_e8.hex_53.Thm_PositivityTheory_Rg_BcB_G8_Fin_unitae_single
import Theorems.hex_00.hex_10.Thm_PositivityTheory_Rg_BcB_G8_Fin_unitae_cpt_fst
import Theorems.hex_a2.hex_f0.Thm_PositivityTheory_Rg_BcB_G8_Fin_unitae_cpt_snd
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
open PositivityTheory.Rg.BcB.G8
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.G8.Fin
theorem _root_.solution : UnitAE := by
  intro E _ _ _ hU a b S _ δ₁ δ₂ h₁ h₂
  have hs₁ : (polE δ₁).Separable := by obtain ⟨-, -, h, -⟩ := h₁; exact h
  have hs₂ : (polE δ₂).Separable := by obtain ⟨-, -, h, -⟩ := h₂; exact h
  have hev := (unitae_single hU a δ₁ hs₁).and (unitae_single hU b δ₂ hs₂)
  filter_upwards [(Subtype.val_injective (p := (· ∈ S))).tendsto_cofinite.eventually hev] with w hw
  obtain ⟨⟨hy1, hc1, hk1⟩, ⟨hy2, hc2, hk2⟩⟩ := hw
  rintro y rfl
  refine ⟨Subgroup.mem_prod.2 ⟨hy1, hy2⟩, ?_, ?_⟩
  · rintro ⟨g1, g2⟩ hg
    have hg' := Subgroup.mem_prod.1 hg
    obtain ⟨t1, ht1, hk1'⟩ := hc1 g1 hg'.1
    obtain ⟨t2, ht2, hk2'⟩ := hc2 g2 hg'.2
    refine ⟨(t1, t2), ?_, Subgroup.mem_prod.2 ⟨hk1', hk2'⟩⟩
    have e1 : t1 * locEl a w.1 δ₁ = locEl a w.1 δ₁ * thL a w.1 t1 := ht1
    have e2 : t2 * locEl b w.1 δ₂ = locEl b w.1 δ₂ * thL b w.1 t2 := ht2
    show (t1, t2) * (locEl a w.1 δ₁, locEl b w.1 δ₂) =
      (locEl a w.1 δ₁, locEl b w.1 δ₂) * ((thL a w.1).prodMap (thL b w.1)) (t1, t2)
    exact Prod.ext e1 e2
  · refine (Subgroup.closure_le _).2 fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := ht
    have e : t * (locEl a w.1 δ₁, locEl b w.1 δ₂) =
        (locEl a w.1 δ₁, locEl b w.1 δ₂) * ((thL a w.1).prodMap (thL b w.1)) t := ht1
    have e1 : t.1 ∈ twCent (thL a w.1) (locEl a w.1 δ₁) := congrArg Prod.fst e
    have e2 : t.2 ∈ twCent (thL b w.1) (locEl b w.1 δ₂) := congrArg Prod.snd e
    exact Subgroup.mem_prod.2 ⟨hk1 _ e1 (unitae_cpt_fst t ht2), hk2 _ e2 (unitae_cpt_snd t ht2)⟩
end PositivityTheory.Rg.BcB.G8.Fin
