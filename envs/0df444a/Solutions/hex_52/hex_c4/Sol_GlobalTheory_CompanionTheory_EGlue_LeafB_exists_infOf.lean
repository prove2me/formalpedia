-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EGlue.LeafB.exists_infOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:41:32.556236+00:00
-- url     : https://prove2.me/submissions/d0f8bb8b-8dfe-4db7-8429-4db87e12998a

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_61.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitTwistBound
import Definitions.hex_1a.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeafBound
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
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EGlue GlobalTheory.CompanionTheory.EGlue.LeafB
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.EGlue.LeafB
theorem _root_.solution (hD : DiscInf) (hT : TopInf) (τ : E →+* ℂ) :
    ∀ {N : ℕ} {t : Tr E N}, t.Good → ∃ m', t.InfOf τ m' := by
  intro N t
  induction t with
  | leaf V z =>
    intro h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨-, hV, -⟩
    · exact ⟨_, 0, hT E τ, rfl⟩
    · obtain ⟨m₀, hm₀⟩ := hD E _ V hV τ
      exact ⟨_, m₀, hm₀, rfl⟩
  | node t₁ t₂ i₁ i₂ =>
    intro h
    obtain ⟨m₁, h₁⟩ := i₁ h.1
    obtain ⟨m₂, h₂⟩ := i₂ h.2
    exact ⟨_, m₁, m₂, h₁, h₂, rfl⟩
end GlobalTheory.CompanionTheory.EGlue.LeafB
