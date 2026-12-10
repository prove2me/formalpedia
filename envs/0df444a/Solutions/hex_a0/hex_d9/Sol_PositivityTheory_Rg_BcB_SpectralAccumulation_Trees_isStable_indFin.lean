-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.isStable_indFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T14:51:56.254316+00:00
-- url     : https://prove2.me/submissions/d917bc6b-d807-4ebf-a933-8a143382d061

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_38.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAut
import Definitions.hex_05.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TrStable
import Theorems.hex_d5.hex_9c.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Trees_lie_mem_indSub
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_db.hex_1a.Thm_GlobalTheory_CuspRep_KFin_kfin_lie
import Theorems.hex_26.hex_52.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_Main_act_cpt_val
import Theorems.hex_3d.hex_ab.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_Main_act_fin_val
import Theorems.hex_8d.hex_4e.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_finVec_rt
import Theorems.hex_89.hex_9e.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_isInd_rt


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
open PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.Rs.InducedTensorMap.Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
theorem _root_.solution {U₁ : Submodule ℂ (Sm E r)} {U₂ : Submodule ℂ (Sm E s)} (hU₁ : IsStable U₁)
    (hU₂ : IsStable U₂) :
    IsStable (Submodule.span ℂ {φ | MemInd2 U₁ U₂ φ ∧ φ ∈ finVec (cptRep E (r + s))}) := by
  have hS : {φ : Sm E (r + s) | MemInd2 U₁ U₂ φ ∧ φ ∈ finVec (cptRep E (r + s))} =
      ((indSub U₁ U₂ ⊓ finVec (cptRep E (r + s)) : Submodule ℂ (Sm E (r + s))) : Set (Sm E (r + s))) :=
    Set.ext fun _ => Iff.rfl
  rw [hS, Submodule.span_eq]
  intro o φ hφ
  obtain ⟨hI, hK⟩ := Submodule.mem_inf.1 hφ
  refine Submodule.mem_inf.2 ?_
  cases o with
  | fin g =>
    have e : act (.fin g) φ = rt E (r + s) (cf (r + s) 1 g) φ := Subtype.ext (by rw [act_fin_val]; rfl)
    rw [e]
    exact ⟨isInd_rt hI 1 g, finVec_rt hK 1 g⟩
  | cpt k =>
    have e : act (.cpt k) φ = rt E (r + s) (cf (r + s) k 1) φ := Subtype.ext (by rw [act_cpt_val]; rfl)
    rw [e]
    exact ⟨isInd_rt hI k 1, finVec_rt hK k 1⟩
  | lie X => exact ⟨lie_mem_indSub hU₁ hU₂ hI hK X, GlobalTheory.CuspRep.KFin.kfin_lie E (r + s) X φ hK⟩
end PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
