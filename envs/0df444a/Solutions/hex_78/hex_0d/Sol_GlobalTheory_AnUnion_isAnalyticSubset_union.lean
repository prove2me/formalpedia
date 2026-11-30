-- Prove2me | solution 1 for GlobalTheory.AnUnion.isAnalyticSubset_union
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:27:53.650849+00:00
-- url     : https://prove2.me/submissions/7c02da93-13ae-4720-b473-e494eec47e8d

import Mathlib
import Definitions.hex_fe.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsAnalyticSubset
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAnalyticInFiniteUnion
import Theorems.hex_d5.hex_08.Thm_GlobalTheory_LogResInt_HasHoloImm_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AnUnion
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
variable {d : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.AnUnion
theorem _root_.solution {A : FinHolAtlas d X} {S T : Set X} (hS : A.IsAnalyticSubset S)
    (hT : A.IsAnalyticSubset T) : A.IsAnalyticSubset (S ∪ T) := by
  intro x
  obtain ⟨W, hW, hxW, r, f, hf, hSW⟩ := hS x
  obtain ⟨W', hW', hxW', r', f', hf', hTW⟩ := hT x
  refine ⟨W ∩ W', hW.inter hW', ⟨hxW, hxW'⟩, r * r',
    fun k y => f (finProdFinEquiv.symm k).1 y * f' (finProdFinEquiv.symm k).2 y,
    fun k j => ?_, ?_⟩
  · have h1 : A.HoloOn (W ∩ W') (f (finProdFinEquiv.symm k).1) :=
      fun j => (hf _ j).mono fun z hz => ⟨hz.1, hz.2.1⟩
    have h2 : A.HoloOn (W ∩ W') (f' (finProdFinEquiv.symm k).2) :=
      fun j => (hf' _ j).mono fun z hz => ⟨hz.1, hz.2.2⟩
    exact (h1 j).mul (h2 j)
  · ext y
    constructor
    · rintro ⟨hy, hyW, hyW'⟩
      refine ⟨⟨hyW, hyW'⟩, fun k => ?_⟩
      rcases hy with hy | hy
      · exact mul_eq_zero_of_left ((hSW.le ⟨hy, hyW⟩).2 _) _
      · exact mul_eq_zero_of_right _ ((hTW.le ⟨hy, hyW'⟩).2 _)
    · rintro ⟨⟨hyW, hyW'⟩, h⟩
      refine ⟨?_, hyW, hyW'⟩
      by_cases h0 : ∀ i, f i y = 0
      · exact Or.inl (hSW.ge ⟨hyW, h0⟩).1
      · obtain ⟨i, hi⟩ := not_forall.1 h0
        refine Or.inr (hTW.ge ⟨hyW', fun i' => ?_⟩).1
        have := h (finProdFinEquiv (i, i'))
        simp only [Equiv.symm_apply_apply] at this
        exact (mul_eq_zero.1 this).resolve_left hi
end GlobalTheory.AnUnion
