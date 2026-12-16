-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.LV.mult_node
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:28:27.366476+00:00
-- url     : https://prove2.me/submissions/3191a0bc-8b50-471b-bba8-f9a4d1bceaf9

import Definitions.hex_42.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TensorSpanEqPairSpace
import Definitions.hex_29.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunctionStatement
import Definitions.hex_b4.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NodeFunctionLeviDecompositionStatement
import Definitions.hex_5b.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoAbsoluteCharacterOneStatement
import Definitions.hex_94.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacterStatement
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultTendsto
import Theorems.hex_67.hex_b4.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_mult_flat
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_20.hex_74.Thm_GlobalTheory_T_node_function_levi_decomposition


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
theorem _root_.solution {r s : ℕ} (t₁ : Tr E r) (t₂ : Tr E s) (γ : ℕ → ℂ) (u : BlockIx (r + s) r → Ad E)
    (m : GA E r × GA E s) (k : Kinf E (r + s)) {c : GL (Fin (r + s)) (Af E)} (hc : c ∈ Cint E (r + s)) :
    mult (Tr.node t₁ t₂) γ (unip u * lev (Ad E) r s m * InducedTensorMap.cf (r + s) k c) =
      mult t₁ γ m.1 * mult t₂ (fun i => γ (i + t₁.twists.length)) m.2 :=
  GlobalTheory.T.node_function_levi_decomposition _ _ (mult_flat _ _) (mult_flat _ _) u m k c hc
end PositivityTheory.Rg.BcB.SpectralAccumulation.LV
