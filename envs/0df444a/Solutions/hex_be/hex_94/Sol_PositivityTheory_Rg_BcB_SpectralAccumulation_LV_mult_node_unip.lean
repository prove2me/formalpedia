-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.LV.mult_node_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:17:11.901094+00:00
-- url     : https://prove2.me/submissions/3a9e581b-48d0-4624-9bcd-f039a5b5dd1b

import Definitions.hex_3f.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultTendsto
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_05.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TrStable
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Definitions.hex_01.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultOperatorShiftsTwist
import Theorems.hex_d2.hex_0a.Thm_P2M_PositivityTheory_Rg_Rs_InducedTensorMap_D_unip_add__2fb7f7fd06a1
import Theorems.hex_65.hex_d0.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_exists_decI
import Theorems.hex_82.hex_09.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_mult_node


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
    (x : GA E (r + s)) : mult (Tr.node t₁ t₂) γ (unip u * x) = mult (Tr.node t₁ t₂) γ x := by
  obtain ⟨q, hc, hx⟩ := exists_decI (r := r) (s := s) x
  rw [hx, ← mul_assoc, ← mul_assoc, ← InducedTensorMap.D.unip_add', mult_node _ _ _ _ _ _ hc, mult_node _ _ _ _ _ _ hc]
end PositivityTheory.Rg.BcB.SpectralAccumulation.LV
