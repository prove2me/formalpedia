-- Prove2me | solution 1 for PositivityTheory.Xgn.LocallyFreeLatticeSpans.sec_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:54:51.91718+00:00
-- url     : https://prove2.me/submissions/c14ea1c7-66b1-49b0-8c30-7bb876f234ee

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Theorems.hex_8d.hex_09.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_exists_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LocallyFreeLatticeSpans
open PositivityTheory.Xgn.A_graph_restrict_bc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
  {V Z : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup Z] [Module Ω Z]
namespace PositivityTheory.Xgn.LocallyFreeLatticeSpans
theorem _root_.solution (Δ : AddSubgroup (V × Z)) (hΔ : ∀ a ∈ R, ∀ v ∈ Δ, a • v ∈ Δ)
    {N : ℕ} (L : AddSubgroup Z) (hL : LocFree R N L) (h : ∀ z, (∃ v, (v, z) ∈ Δ) ↔ z ∈ L) :
    ∃ σ : Z →ₗ[Ω] V, ∀ v z, (v, z) ∈ Δ → (σ z, z) ∈ Δ := by
  obtain ⟨σ, h1, h2⟩ := exists_lift R Δ hΔ (LinearMap.snd Ω V Z) LinearMap.id L hL fun z hz => by
    obtain ⟨v, hv⟩ := (h z).2 hz
    exact ⟨_, hv, rfl⟩
  refine ⟨LinearMap.fst Ω V Z ∘ₗ σ, fun v z hvz => ?_⟩
  have h5 : (σ z).2 = z := h1 z
  have h6 := h2 z ((h z).1 ⟨v, hvz⟩)
  rw [← Prod.mk.eta (p := σ z), h5] at h6
  exact h6
end PositivityTheory.Xgn.LocallyFreeLatticeSpans
