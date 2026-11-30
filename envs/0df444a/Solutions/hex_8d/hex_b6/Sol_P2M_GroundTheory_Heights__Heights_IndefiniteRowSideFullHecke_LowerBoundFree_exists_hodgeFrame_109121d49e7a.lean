-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_exists_hodgeFrame_109121d49e7a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:40:43.090794+00:00
-- url     : https://prove2.me/submissions/b1080269-4945-4921-be5b-a42e8eeed82c

import Mathlib
import Definitions.hex_e8.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_IsHodgeFibrePt
import Definitions.hex_0c.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PlueckerCoordinates_FlagLine
import Definitions.hex_9e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuModelPointSteps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
theorem _root_.solution (D : ComponentDataHodge II Ψ K ι Ω E) :
    ∃ b : ∀ τ, Fin D.N → E τ, ∀ τ, IsHodgeFrame D τ (b τ) := by
  have hy : ∀ k, ∃ i, D.y ⟨k, i⟩ ≠ 0 := by
    intro k
    obtain ⟨i, hi⟩ := D.arith.2.1.2.2 k
    refine ⟨i, fun h => hi ?_⟩
    show mConeMap D.y (X ⟨k, i⟩) = 0
    simp [mConeMap, h]
  choose c hc using hy
  have hseg : segreCoord D.y c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hc k
  have : ∀ τ, ∃ b : Fin D.N → E τ, IsHodgeFrame D τ b := by
    intro τ
    obtain ⟨m, f, a, -, -, hsum, hfr⟩ := D.hodge τ c hseg
    obtain ⟨l, hl⟩ : ∃ l, f l ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      simp [h] at hsum
    obtain ⟨b, hb, hspan⟩ := hfr l hl
    exact ⟨b, c, f l, hb, hspan⟩
  choose b hb using this
  exact ⟨b, hb⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
