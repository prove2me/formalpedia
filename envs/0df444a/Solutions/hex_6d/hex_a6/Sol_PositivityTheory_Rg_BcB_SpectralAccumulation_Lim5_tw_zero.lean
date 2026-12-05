-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5.tw_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:16:37.309698+00:00
-- url     : https://prove2.me/submissions/3d455516-f596-4944-98be-31524d31f187

import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_c4.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_LengthTwistsOfStrip
import Theorems.hex_a0.hex_bf.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Lim5_mulChi_absC_zero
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
variable {N : ℕ}
theorem solution (V : Submodule ℂ (Sm E N)) : tw V 0 = V := by
  ext φ
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    simpa [mulChi_absC_zero] using hψ
  · intro hφ
    exact ⟨φ, hφ, mulChi_absC_zero φ⟩
