-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.block_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:29.492918+00:00
-- url     : https://prove2.me/submissions/0eea43fe-a56c-4243-90b9-0eebb0647c99

import Definitions.hex_c4.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_LengthTwistsOfStrip
import Definitions.hex_76.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_InfInd2Holds
import Definitions.hex_88.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_Bounds
import Theorems.hex_e6.hex_65.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_side_bound
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a4.hex_87.Thm_PositivityTheory_Rg_Rs_infInd2_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
theorem _root_.solution {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {V : Submodule ℂ (Sm E (r + s))} {V₁ : Submodule ℂ (Sm E r)}
    {V₂ : Submodule ℂ (Sm E s)} {z₁ z₂ : ℂ} {R C₁ C₂ : ℝ} (hV : IsDiscrete V) (hV₁ : IsDiscrete V₁)
    (hV₂ : IsDiscrete V₂) (hemb : Emb V (MemInd2 (tw V₁ z₁) (tw V₂ z₂))) (hR : InfBdd R V)
    (hC₁ : ∀ (U : Submodule ℂ (Sm E r)) (m : (E →+* ℂ) → Multiset ℂ), IsDiscrete U →
      (∀ τ, HasInfCharGL U τ (m τ)) → ‖∑ τ, (m τ).sum‖ ≤ C₁)
    (hC₂ : ∀ (U : Submodule ℂ (Sm E s)) (m : (E →+* ℂ) → Multiset ℂ), IsDiscrete U →
      (∀ τ, HasInfCharGL U τ (m τ)) → ‖∑ τ, (m τ).sum‖ ≤ C₂) :
    ‖z₁ - (s : ℂ) / 2‖ ≤ R + |C₁| ∧ ‖z₂ + (r : ℂ) / 2‖ ≤ R + |C₂| ∧
      InfBdd (2 * R + |C₁|) V₁ ∧ InfBdd (2 * R + |C₂|) V₂ := by
  have key : ∀ τ, ∃ m₁ m₂, HasInfCharGL V₁ τ m₁ ∧ HasInfCharGL V₂ τ m₂ ∧
      (m₁.map (· + (z₁ - (s : ℂ) / 2)) ≤ (hR τ).choose) ∧ (m₂.map (· + (z₂ + (r : ℂ) / 2)) ≤ (hR τ).choose) := by
    intro τ
    obtain ⟨m₁, m₂, h₁, h₂, he⟩ := infInd2_holds E r s V V₁ V₂ z₁ z₂ hV hV₁ hV₂ hemb τ _ (hR τ).choose_spec.1
    refine ⟨m₁, m₂, h₁, h₂, ?_, ?_⟩
    · rw [he]; exact Multiset.le_add_right _ _
    · rw [he]; exact Multiset.le_add_left _ _
  choose m₁ m₂ h₁ h₂ hl₁ hl₂ using key
  have hRb : ∀ τ, ∀ x ∈ (hR τ).choose, ‖x‖ ≤ R := fun τ => (hR τ).choose_spec.2
  obtain ⟨a₁, b₁⟩ := side_bound hr (fun τ => (hR τ).choose) m₁ (z₁ - (s : ℂ) / 2) R C₁ (fun τ => (h₁ τ).1) hl₁ hRb
    (hC₁ V₁ m₁ hV₁ h₁)
  obtain ⟨a₂, b₂⟩ := side_bound hs (fun τ => (hR τ).choose) m₂ (z₂ + (r : ℂ) / 2) R C₂ (fun τ => (h₂ τ).1) hl₂ hRb
    (hC₂ V₂ m₂ hV₂ h₂)
  exact ⟨a₁, a₂, fun τ => ⟨m₁ τ, h₁ τ, b₁ τ⟩, fun τ => ⟨m₂ τ, h₂ τ, b₂ τ⟩⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
