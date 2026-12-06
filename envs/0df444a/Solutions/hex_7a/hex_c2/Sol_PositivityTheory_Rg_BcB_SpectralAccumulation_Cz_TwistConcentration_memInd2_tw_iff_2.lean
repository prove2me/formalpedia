-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.TwistConcentration.memInd2_tw_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:20:04.238723+00:00
-- url     : https://prove2.me/submissions/8b269c88-a31f-4f9d-b4c7-c298e32b436d

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Definitions.hex_10.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTwConc
import Theorems.hex_ed.hex_f1.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistConcentration_tw_tw
import Theorems.hex_59.hex_1b.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistConcentration_tw_zero__b6e522b63c12
import Theorems.hex_13.hex_b1.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_TwistConcentration_memInd2_tw
import Theorems.hex_18.hex_30.Thm_Formalism_DivisionValues_Rb_tw_tw
import Theorems.hex_db.hex_27.Thm_GlobalTheory_CuspRep_CGu_tw_tw
import Theorems.hex_f5.hex_ab.Thm_P2M_PositivityTheory_Rg_Rs_ParabolicProjection_mulChi_absC_neg__04cb15bd8d2a
import Theorems.hex_58.hex_88.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_mulChi_mem_finVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin GlobalTheory.SmGL PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.TwistConcentration
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r s : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.TwistConcentration
theorem _root_.solution {W₁ : Submodule ℂ (Sm E r)} {W₂ : Submodule ℂ (Sm E s)} (z : ℂ) (ψ : Sm E (r + s)) :
    (MemInd2 (tw W₁ z) (tw W₂ z) ψ ∧ ψ ∈ GlobalTheory.DiscSpec.finVec (cptRep E (r + s))) ↔
      ∃ φ, (MemInd2 W₁ W₂ φ ∧ φ ∈ GlobalTheory.DiscSpec.finVec (cptRep E (r + s))) ∧ mulChi (r + s) (Model.absC E z) φ = ψ := by
  constructor
  · rintro ⟨h, hK⟩
    refine ⟨mulChi (r + s) (Model.absC E (-z)) ψ, ⟨?_, Trees.mulChi_mem_finVec _ hK⟩, ParabolicProjection.mulChi_absC_neg' _ z ψ⟩
    have h2 := memInd2_tw (-z) h
    rwa [tw_tw, tw_tw, add_neg_cancel, tw_zero', tw_zero'] at h2
  · rintro ⟨φ, ⟨hφ, hK⟩, rfl⟩
    exact ⟨memInd2_tw z hφ, Trees.mulChi_mem_finVec _ hK⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.TwistConcentration
