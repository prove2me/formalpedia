-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EGlue.disc_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:11:14.602112+00:00
-- url     : https://prove2.me/submissions/d567772f-a214-4e23-8457-d268a87ec196

import Mathlib
import Definitions.hex_01.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TreeParts
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {a b : ℕ}
namespace GlobalTheory.CompanionTheory.EGlue
theorem _root_.solution : ∀ {N : ℕ} {t : Tr E N}, t.Disc → t.AllLeaves fun _ V => IsStable V := by
  intro N t
  induction t with
  | leaf V z =>
    intro h
    rcases h with ⟨-, rfl, -⟩ | h
    · exact fun _ _ _ => trivial
    · exact h.2.stable
  | node t₁ t₂ i₁ i₂ => exact fun h => ⟨i₁ h.1, i₂ h.2⟩
end GlobalTheory.CompanionTheory.EGlue
