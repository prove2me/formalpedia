-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KeyAsm.exists_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:05:08.548657+00:00
-- url     : https://prove2.me/submissions/c480520a-cdd5-4ed0-aaff-3f6ab4373d9f

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.KeyAsm
theorem _root_.solution {S : Type*} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]
    {A : ℕ → Type*} [∀ m, AddCommGroup (A m)] [∀ m, Module ℂ (A m)] (f : ∀ m, A m →ₗ[ℂ] S)
    (hall : ∀ y, ∃ (m : ℕ) (a : A m), f m a = y)
    (hmono : ∀ m m', m ≤ m' → ∀ a : A m, ∃ a' : A m', f m' a' = f m a) :
    ∃ m, Function.Surjective (f m) := by
  let b := Module.finBasis ℂ S
  choose M a ha using fun i => hall (b i)
  refine ⟨Finset.univ.sup M, ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨a', h⟩ := hmono _ _ (Finset.le_sup (Finset.mem_univ i)) (a i)
  exact ⟨a', h.trans (ha i)⟩
end GlobalTheory.CompanionTheory.KeyAsm
