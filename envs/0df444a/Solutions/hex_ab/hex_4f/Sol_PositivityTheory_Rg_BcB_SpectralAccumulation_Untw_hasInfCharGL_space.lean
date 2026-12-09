-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Untw.hasInfCharGL_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:42:13.020842+00:00
-- url     : https://prove2.me/submissions/9c489393-1b9a-49ae-9ab4-cf9786da0d30

import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_76.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_InfInd2Holds
import Definitions.hex_dd.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceOperatorEigenvalueSum
import Definitions.hex_ef.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieCentralElementTrace
import Definitions.hex_b1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivSplitCentre
import Definitions.hex_8b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasInfCharGL
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
import Definitions.hex_b2.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_UntwistedCharacters_HasInfCharGLTopZero
import Theorems.hex_15.hex_cf.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Untw_hasInfCharGL_mono
import Theorems.hex_fe.hex_7a.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Untw_hasInfCharGL_tw
import Theorems.hex_8a.hex_ca.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Untw_hasInfCharGL_node

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Untw
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Untw
theorem _root_.solution {N : ℕ} (t : Tr E N) (τ : E →+* ℂ) (m : Multiset ℂ) (h : t.InfOf τ m) :
    HasInfCharGL t.space τ m := by
  induction t generalizing m with
  | leaf V z =>
    obtain ⟨m₀, h₀, rfl⟩ := h
    exact hasInfCharGL_tw h₀ z
  | @node r s t₁ t₂ ih₁ ih₂ =>
    obtain ⟨m₁, m₂, h₁, h₂, rfl⟩ := h
    refine hasInfCharGL_mono (hasInfCharGL_node (ih₁ m₁ h₁) (ih₂ m₂ h₂)) ?_
    rw [Tr.space]
    exact Submodule.span_mono fun φ hφ => hφ.1
end PositivityTheory.Rg.BcB.SpectralAccumulation.Untw
