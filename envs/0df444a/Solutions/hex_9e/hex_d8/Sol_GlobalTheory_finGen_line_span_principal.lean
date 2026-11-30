-- Prove2me | solution 1 for GlobalTheory.finGen_line_span_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:12:11.646312+00:00
-- url     : https://prove2.me/submissions/64068109-efdc-4d14-a012-d6f245247cf8

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_52.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneLatticeSpanSingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O]
    [Algebra O C] (V : Type) [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
    (I : Type) [Finite I] (u : I → V) (hv : v.Integers O) (h1 : Module.finrank C V = 1)
    (hu : ∃ i, u i ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ Submodule.span O (Set.range u) = Submodule.span O {w} := by
  obtain ⟨e, -, he⟩ := finrank_eq_one_iff'.mp h1
  choose c hc using fun i => he (u i)
  obtain ⟨j, hj⟩ := hu
  haveI : Nonempty I := ⟨j⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun i => v (c i))
  have hcj : c j ≠ 0 := by
    rintro h; apply hj; rw [← hc j, h, zero_smul]
  have hc0 : c i0 ≠ 0 := by
    intro h
    have := hi0 j
    rw [h, map_zero] at this
    exact hcj ((Valuation.zero_iff v).mp (le_antisymm this zero_le'))
  have key : ∀ i, ∃ t : O, u i = t • u i0 := by
    intro i
    have hle : v (c i / c i0) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff v).mpr hc0)]
      exact hi0 i
    obtain ⟨t, ht⟩ := hv.exists_of_le_one hle
    refine ⟨t, ?_⟩
    rw [← algebraMap_smul C t (u i0), ht, ← hc i, ← hc i0, smul_smul, div_mul_cancel₀ _ hc0]
  refine ⟨u i0, ?_, ?_⟩
  · rw [← hc i0]; exact smul_ne_zero hc0 (by rintro rfl; apply hj; rw [← hc j, smul_zero])
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      obtain ⟨t, ht⟩ := key i
      rw [ht]; exact Submodule.smul_mem _ t (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨i0, rfl⟩
end GlobalTheory
