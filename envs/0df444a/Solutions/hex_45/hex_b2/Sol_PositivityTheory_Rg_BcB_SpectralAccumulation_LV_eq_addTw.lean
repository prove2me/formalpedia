-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.LV.eq_addTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:36:18.4042+00:00
-- url     : https://prove2.me/submissions/86a51a30-2c74-4d86-8587-ab3925a92823

import Definitions.hex_3f.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultTendsto
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_05.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TrStable
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Definitions.hex_01.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultOperatorShiftsTwist
import Theorems.hex_3b.hex_0b.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_strip_twists_length
import Theorems.hex_e1.hex_23.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_addTw_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction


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
theorem _root_.solution {N : ℕ} (t : Tr E N) : t = t.strip.addTw fun i => t.twists.getD i 0 := by
  induction t with
  | leaf V z =>
    change Tr.leaf V z = Tr.leaf V (0 + z)
    rw [zero_add]
  | node t₁ t₂ ih₁ ih₂ =>
    change Tr.node t₁ t₂ = Tr.node (t₁.strip.addTw fun i => (t₁.twists ++ t₂.twists).getD i 0)
      (t₂.strip.addTw fun i => (t₁.twists ++ t₂.twists).getD (i + t₁.strip.twists.length) 0)
    have e₁ : t₁.strip.addTw (fun i => (t₁.twists ++ t₂.twists).getD i 0) =
        t₁.strip.addTw fun i => t₁.twists.getD i 0 := by
      refine addTw_congr _ fun i hi => ?_
      rw [strip_twists_length] at hi
      exact List.getD_append _ _ _ _ hi
    have e₂ : t₂.strip.addTw (fun i => (t₁.twists ++ t₂.twists).getD (i + t₁.strip.twists.length) 0) =
        t₂.strip.addTw fun i => t₂.twists.getD i 0 := by
      refine addTw_congr _ fun i _ => ?_
      rw [strip_twists_length, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]
    rw [e₁, e₂, ← ih₁, ← ih₂]
end PositivityTheory.Rg.BcB.SpectralAccumulation.LV
