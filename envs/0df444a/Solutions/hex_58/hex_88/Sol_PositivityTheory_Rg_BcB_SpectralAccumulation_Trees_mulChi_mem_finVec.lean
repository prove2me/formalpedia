-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.mulChi_mem_finVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:53.228729+00:00
-- url     : https://prove2.me/submissions/5f1a1f8b-dabe-4c32-b6f3-26436f3cb44b

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
theorem _root_.solution {n : ℕ} (χ : HChar E) {φ : Sm E n} (h : φ ∈ finVec (cptRep E n)) :
    mulChi n χ φ ∈ finVec (cptRep E n) := by
  haveI h' : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => cptRep E n k φ)) := h
  change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k => cptRep E n k (mulChi n χ φ)))
  refine Submodule.finiteDimensional_of_le
    (S₂ := (Submodule.span ℂ (Set.range fun k => cptRep E n k φ) ⊔ Submodule.span ℂ {φ}).map
      (mulChi n χ).toLinearMap) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, rfl⟩
  exact ⟨_, add_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨k, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self φ))),
    (act_mulChi χ (.cpt k) φ).symm⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
