-- Prove2me | solution 1 for GlobalTheory.AnUnion.exists_subset_of_subset_iUnion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:02:28.202741+00:00
-- url     : https://prove2.me/submissions/ca8f09c2-b95e-4329-82e1-ae7455ea3fa8

import Mathlib
import Definitions.hex_fe.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsAnalyticSubset
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAnalyticInFiniteUnion
import Theorems.hex_10.hex_19.Thm_GlobalTheory_AnUnion_isAnalyticSubset_iUnion
import Theorems.hex_a7.hex_ff.Thm_GlobalTheory_LogResInt_isAnalyticSubset_inter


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
theorem _root_.solution : ∀ (d : ℕ) (X : Type) [TopologicalSpace X]
    (At : FinHolAtlas d X) (C : Set X) (r : ℕ) (Zs : Fin r → Set X),
    IsIrreducibleAnalytic At C → (∀ i, At.IsAnalyticSubset (Zs i)) → C ⊆ ⋃ i, Zs i →
    ∃ i, C ⊆ Zs i := by
  intro d X _ At C r
  induction r with
  | zero =>
    intro Zs hC _ hsub
    obtain ⟨x, hx⟩ := hC.2.1
    simpa using hsub hx
  | succ r ih =>
    intro Zs hC hZ hsub
    rw [Set.iUnion_fin_add_one_eq_iUnion_succ] at hsub
    have hU := isAnalyticSubset_iUnion r (fun i => Zs i.succ) fun i => hZ i.succ
    rcases hC.2.2 _ _ (isAnalyticSubset_inter hC.1 (hZ 0)) (isAnalyticSubset_inter hC.1 hU)
      (by rw [← Set.inter_union_distrib_left]; exact (Set.inter_eq_left.2 hsub).symm) with h | h
    · exact ⟨0, Set.inter_eq_left.1 h.symm⟩
    · obtain ⟨i, hi⟩ := ih (fun i => Zs i.succ) hC (fun i => hZ i.succ) (Set.inter_eq_left.1 h.symm)
      exact ⟨i.succ, hi⟩
end GlobalTheory.AnUnion
