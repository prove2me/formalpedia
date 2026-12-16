-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.graft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:16.49866+00:00
-- url     : https://prove2.me/submissions/2bce1773-5f43-4a9a-8c9d-fecec570f9d5

import Definitions.hex_05.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TrStable
import Definitions.hex_37.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TensOpMaps
import Theorems.hex_29.hex_e3.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_node_space
import Theorems.hex_b7.hex_12.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_emb_ind
import Theorems.hex_5b.hex_b9.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_isStable_tw
import Theorems.hex_dc.hex_d6.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_twMap_equiv
import Theorems.hex_62.hex_49.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_twMap_mem
import Theorems.hex_65.hex_1f.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_twMap_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
open PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.Rs.InducedTensorMap.Main PositivityTheory.Rg.Rs.ParabolicProjection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
theorem _root_.solution : Graft := by
  intro E _ _ _ r s t₁ t₁' t₂ t₂' hs₁ _ hs₂ _ h₁ h₂
  obtain ⟨f₁, hf₁, hi₁, he₁⟩ := h₁
  obtain ⟨f₂, hf₂, hi₂, he₂⟩ := h₂
  rw [node_space, node_space]
  exact emb_ind (isStable_tw hs₁ _) (isStable_tw hs₂ _) (twMap_mem hf₁) (twMap_mem hf₂) (twMap_ne hi₁)
    (twMap_ne hi₂) (twMap_equiv hs₁ he₁) (twMap_equiv hs₂ he₂)
end PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
