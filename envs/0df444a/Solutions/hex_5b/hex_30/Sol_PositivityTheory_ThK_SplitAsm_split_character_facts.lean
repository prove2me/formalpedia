-- Prove2me | solution 1 for PositivityTheory.ThK.SplitAsm.split_character_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:59:52.604201+00:00
-- url     : https://prove2.me/submissions/dc85e144-4207-4549-ade9-a35be400e8c0

import Definitions.hex_a7.hex_66.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitAsm
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_e6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GSEqZeroOfLt
import Definitions.hex_57.hex_15.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitCharacterFacts
import Theorems.hex_ea.hex_e0.Thm_PositivityTheory_ThK_SplitAsm_condLE_add
import Theorems.hex_70.hex_4e.Thm_PositivityTheory_ThK_SplitAsm_isUnram_chrW_iff
import Theorems.hex_5d.hex_75.Thm_PositivityTheory_ThK_SplitAsm_continuous_chrW
import Theorems.hex_9f.hex_fc.Thm_PositivityTheory_ThK_SplitAsm_chrW_div
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_15.Thm_GlobalTheory_AdelicU_splitPrime_under
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_3f.hex_9b.Thm_GlobalTheory_GaussNonvanish_exists_condLE
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitAsm
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip
open ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {v : Pl F}
namespace PositivityTheory.ThK.SplitAsm
theorem _root_.solution : ChrFacts := by
  intro F E _ _ _ _ _ B X a a' v τ hG
  obtain ⟨heckeα, heckeβ, -, -, -, -, -, -, ram, unrα, unrβ, -⟩ := hG
  have hu : GlobalTheory.SplitFlip.IsUnif (unifAt v) := by
    delta GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.unifAt
    exact Exists.choose_spec _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact Circle.norm_coe _
  · intro x
    exact Circle.norm_coe _
  · exact chrW_div X.α X.β τ
  · obtain ⟨e₁, h₁⟩ := GlobalTheory.GaussNonvanish.exists_condLE hu (chrW X.α τ) (continuous_chrW heckeα.1 τ)
    obtain ⟨e₂, h₂⟩ := GlobalTheory.GaussNonvanish.exists_condLE hu (chrW X.β τ) (continuous_chrW heckeβ.1 τ)
    refine ⟨e₁ + e₂, condLE_add hu e₂ h₁, ?_⟩
    rw [add_comm]
    exact condLE_add hu e₁ h₂
  · intro hvT hU
    rw [isUnram_chrW_iff] at hU
    refine ram (splitPrime τ) ?_ hU
    rw [GlobalTheory.AdelicU.splitPrime_under]
    exact hvT
  · intro hvT
    have hw : splitPrime τ ∉ GlobalTheory.LFun.above E (X.T : Set (Pl F)) := by
      intro hm
      apply hvT
      have hm' : HeightOneSpectrum.under (NumberField.RingOfIntegers F) (splitPrime τ) ∈ (X.T : Set (Pl F)) := hm
      rw [GlobalTheory.AdelicU.splitPrime_under] at hm'
      exact hm'
    exact ⟨(isUnram_chrW_iff _ _).mpr (unrα _ hw), (isUnram_chrW_iff _ _).mpr (unrβ _ hw)⟩
end PositivityTheory.ThK.SplitAsm
