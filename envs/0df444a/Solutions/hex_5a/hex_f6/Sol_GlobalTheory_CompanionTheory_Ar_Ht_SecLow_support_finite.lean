-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.SecLow.support_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:39:28.238133+00:00
-- url     : https://prove2.me/submissions/175a9b19-a1e5-4a0c-9eed-d6f02e8e87b1

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.SecLow
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp
  GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.Ht.SecLow
theorem _root_.solution (w : (Σ k, ι k) → L) (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) (a : K → ℝ) :
    (Function.support fun v : FinitePlace L => ∑ k, a k * Real.log (⨆ i, v (w ⟨k, i⟩))).Finite := by
  classical
  have hS : (⋃ p : {p : Σ k, ι k // w p ≠ 0},
      Function.mulSupport fun v : FinitePlace L => v (w p.1)).Finite :=
    Set.finite_iUnion fun p => FinitePlace.hasFiniteMulSupport p.2
  refine hS.subset fun v hv => ?_
  by_contra hnot
  have hone : ∀ p, w p ≠ 0 → v (w p) = 1 := fun p hp => by
    by_contra h1
    exact hnot (Set.mem_iUnion.2 ⟨⟨p, hp⟩, h1⟩)
  refine hv (Finset.sum_eq_zero fun k _ => ?_)
  obtain ⟨i, hi⟩ := hw k
  haveI : Nonempty (ι k) := ⟨i⟩
  have h1 : (⨆ i, v (w ⟨k, i⟩)) = 1 := by
    refine le_antisymm (ciSup_le fun j => ?_) ?_
    · by_cases hj : w ⟨k, j⟩ = 0
      · simp [hj]
      · exact (hone _ hj).le
    · exact (hone _ hi).ge.trans (le_ciSup (f := fun i => v (w ⟨k, i⟩)) (Set.finite_range _).bddAbove i)
  simp [h1]
end GlobalTheory.CompanionTheory.Ar.Ht.SecLow
