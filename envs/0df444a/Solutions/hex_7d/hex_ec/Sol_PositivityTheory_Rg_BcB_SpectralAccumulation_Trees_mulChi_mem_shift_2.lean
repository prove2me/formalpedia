-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.mulChi_mem_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:16:54.394916+00:00
-- url     : https://prove2.me/submissions/1f899e0e-f3bf-44c1-b457-b835643c36d3

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Theorems.hex_43.hex_4c.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_mulChi_absC_comp
import Theorems.hex_58.hex_88.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_mulChi_mem_finVec
import Theorems.hex_b6.hex_35.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_memInd2_mulChi
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add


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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.ParabolicProjection
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
theorem _root_.solution (z : ℂ) {N : ℕ} (t : Tr E N) :
    ∀ φ ∈ t.space, mulChi N (Model.absC E z) φ ∈ (t.shift z).space := by
  induction t with
  | leaf V z' =>
    rintro _ ⟨ψ, hψ, rfl⟩
    exact ⟨ψ, hψ, (mulChi_absC_comp _ _ _ _).symm⟩
  | @node r s t₁ t₂ ih₁ ih₂ =>
    intro φ hφ
    have hA : ∀ ψ ∈ tw t₁.space ((s : ℂ) / 2), mulChi r (Model.absC E z) ψ ∈ tw (t₁.shift z).space ((s : ℂ) / 2) := by
      rintro _ ⟨ψ, hψ, rfl⟩
      refine ⟨_, ih₁ ψ hψ, ?_⟩
      change mulChi r _ (mulChi r _ ψ) = mulChi r _ (mulChi r _ ψ)
      rw [mulChi_absC_comp, mulChi_absC_comp, add_comm]
    have hB : ∀ ψ ∈ tw t₂.space (-(r : ℂ) / 2), mulChi s (Model.absC E z) ψ ∈ tw (t₂.shift z).space (-(r : ℂ) / 2) := by
      rintro _ ⟨ψ, hψ, rfl⟩
      refine ⟨_, ih₂ ψ hψ, ?_⟩
      change mulChi s _ (mulChi s _ ψ) = mulChi s _ (mulChi s _ ψ)
      rw [mulChi_absC_comp, mulChi_absC_comp, add_comm]
    change φ ∈ Submodule.span ℂ _ at hφ
    change _ ∈ Submodule.span ℂ _
    induction hφ using Submodule.span_induction with
    | mem φ h => exact Submodule.subset_span ⟨memInd2_mulChi z hA hB h.1, mulChi_mem_finVec _ h.2⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
end PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
