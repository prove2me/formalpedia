-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.exists_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:27:14.81953+00:00
-- url     : https://prove2.me/submissions/21cf8034-3d0f-4ac8-8ed6-230221371a88

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type} [∀ k, Fintype (J k)]
  [∀ k, Fintype (J' k)] {κ : K → K'} {v : (Σ k, J k) → (Σ k, J' k)}
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution (hv : AI.I1.IsBlockMap κ v) (c' : ∀ k', J' k') (d' : ∀ k, J k) :
    ∃ c'' : ∀ k', J' k', (∀ k, (⟨κ k, c'' (κ k)⟩ : Σ k', J' k') = v ⟨k, d' k⟩) ∧
      ∀ k', k' ∉ Set.range κ → c'' k' = c' k' := by
  classical
  have hs : ∀ (s : Σ k', J' k') (k' : K') (e : s.1 = k'), (⟨k', e ▸ s.2⟩ : Σ k', J' k') = s := by
    rintro ⟨a, b⟩ k' rfl
    rfl
  refine ⟨fun k' => if h : ∃ k, κ k = k' then
      ((hv.2.2.1 ⟨h.choose, d' h.choose⟩).trans h.choose_spec) ▸ (v ⟨h.choose, d' h.choose⟩).2 else c' k', ?_, ?_⟩
  · intro k
    have h : ∃ k₀, κ k₀ = κ k := ⟨k, rfl⟩
    simp only [dif_pos h]
    rw [hs]
    have : h.choose = k := hv.1 h.choose_spec
    rw [this]
  · intro k' hk
    have : ¬ ∃ k, κ k = k' := hk
    simp only [dif_neg this]
end GlobalTheory.CompanionTheory.Ar.FlagPull
