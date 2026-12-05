-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.twShift
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:14:17.100021+00:00
-- url     : https://prove2.me/submissions/3fd8a090-e749-461c-bff7-f6b79eec1b11

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Theorems.hex_7d.hex_ec.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_mulChi_mem_shift
import Theorems.hex_c6.hex_14.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_mulChi_absC_neg
import Theorems.hex_8f.hex_db.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_twMap_apply
import Theorems.hex_dc.hex_d6.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_twMap_equiv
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.ParabolicProjection
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution : TwShift := by
  rintro E _ _ _ N V t z hV ⟨f, hf, hinj, heq⟩
  refine ⟨twMap N z f, ?_, twMap_ne hinj, twMap_equiv hV heq⟩
  rintro _ ⟨φ, hφ, rfl⟩
  change twMap N z f (mulChi N (Model.absC E z) φ) ∈ _
  rw [twMap_apply, mulChi_absC_neg]
  exact mulChi_mem_shift z t _ (hf φ hφ)
