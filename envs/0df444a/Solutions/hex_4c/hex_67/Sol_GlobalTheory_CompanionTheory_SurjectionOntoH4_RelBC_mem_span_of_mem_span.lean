-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC.mem_span_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:11.54113+00:00
-- url     : https://prove2.me/submissions/2ab84118-2792-44f8-a671-14183068a67e

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ac.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
open GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
open TensorProduct
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
theorem _root_.solution {Q R N : Type*} [CommRing Q] [CommRing R] [Algebra Q R] [AddCommGroup N] [Module R N]
    [Module Q N] [IsScalarTower Q R N] (G : Set R) (hG : ∀ r : R, r ∈ Submodule.span Q G) (X : Set N)
    (hX : ∀ c ∈ G, ∀ x ∈ X, c • x ∈ X) {y : N} (hy : y ∈ Submodule.span R X) : y ∈ Submodule.span Q X := by
  have h1 : ∀ (r : R), ∀ x ∈ X, r • x ∈ Submodule.span Q X := by
    intro r x hx
    have hr := hG r
    induction hr using Submodule.span_induction with
    | mem c hc => exact Submodule.subset_span (hX c hc x hx)
    | zero => rw [zero_smul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_smul]; exact Submodule.add_mem _ ha hb
    | smul q a _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ q ha
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r x _ hx =>
    have h2 : ∀ z ∈ Submodule.span Q X, r • z ∈ Submodule.span Q X := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx => exact h1 r x hx
      | zero => rw [smul_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
      | smul q a _ ha => rw [smul_comm r q a]; exact Submodule.smul_mem _ q ha
    exact h2 x hx
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
