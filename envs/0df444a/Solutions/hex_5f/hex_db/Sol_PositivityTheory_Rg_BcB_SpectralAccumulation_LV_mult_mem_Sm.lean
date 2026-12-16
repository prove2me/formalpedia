-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.LV.mult_mem_Sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:28:13.959755+00:00
-- url     : https://prove2.me/submissions/06707498-a444-44a4-bed9-9821e1af3420

import Definitions.hex_42.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TensorSpanEqPairSpace
import Definitions.hex_29.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunctionStatement
import Definitions.hex_b4.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NodeFunctionLeviDecompositionStatement
import Definitions.hex_5b.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoAbsoluteCharacterOneStatement
import Definitions.hex_94.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacterStatement
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultTendsto
import Theorems.hex_67.hex_b4.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_mult_flat
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.LV
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.LV
theorem _root_.solution {N : ℕ} (b : Tr E N) (γ : ℕ → ℂ) : mult b γ ∈ Sm E N :=
  (mult_flat b γ).sm
end PositivityTheory.Rg.BcB.SpectralAccumulation.LV
