-- Prove2me | solution 1 for CuiWangWei2026.cor_reduction
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:36:55.104266+00:00
-- url     : https://prove2.me/submissions/a1624ede-a68e-4830-859b-0009ac655f18

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib
open CuiWangWei2026

open Finset

theorem solution
    (hmain : ∀ n m : ℕ, 1 ≤ n → m ≤ n + 4 → ∀ v : Valuations n m, IsMonotoneVal v →
      IsNonnegVal v → HasCompleteEFX v)
    (hamm : ∀ n m : ℕ, 3 ≤ n → n + 5 ≤ m →
      ∃ v : Valuations n m, IsWeightedCoverage v ∧ ¬ HasCompleteEFX v)
    (n m : ℕ) (hn : 3 ≤ n) :
    ((∀ v : Valuations n m, IsMonotoneVal v → IsNonnegVal v → HasCompleteEFX v) ↔ m ≤ n + 4) ∧
    ((∀ v : Valuations n m, IsMonotoneVal v → IsNonnegVal v → IsSubmodularVal v →
        HasCompleteEFX v) ↔ m ≤ n + 4) ∧
    ((∀ v : Valuations n m, IsWeightedCoverage v → HasCompleteEFX v) ↔ m ≤ n + 4) := by
  have cc : ∀ v : Valuations n m, IsWeightedCoverage v → IsMonotoneVal v ∧ IsNonnegVal v ∧ IsSubmodularVal v := by
    intro v hv
    obtain ⟨F, w, C, hw, hvw⟩ := hv
    refine ⟨fun i S T hST => ?_, fun i S => ?_, fun i S T => ?_⟩
    · rw [hvw, hvw]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset_biUnion_of_subset_left _ hST) (fun f _ _ => hw f)
    · rw [hvw]; exact Finset.sum_nonneg (fun f _ => hw f)
    · rw [hvw, hvw, hvw, hvw, Finset.union_biUnion]
      have h1 : (S ∩ T).biUnion (C i) ⊆ S.biUnion (C i) ∩ T.biUnion (C i) := by
        intro f hf
        simp only [Finset.mem_biUnion, Finset.mem_inter] at hf ⊢
        obtain ⟨g, ⟨hgS, hgT⟩, hf⟩ := hf
        exact ⟨⟨g, hgS, hf⟩, ⟨g, hgT, hf⟩⟩
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg h1 (fun f _ _ => hw f)
      have h3 := Finset.sum_union_inter (s₁ := S.biUnion (C i)) (s₂ := T.biUnion (C i)) (f := w)
      linarith
  have fwd : m ≤ n + 4 → ∀ v : Valuations n m, IsMonotoneVal v → IsNonnegVal v → HasCompleteEFX v :=
    fun hm v hv hnn => hmain n m (by omega) hm v hv hnn
  have bwd : (∀ v : Valuations n m, IsWeightedCoverage v → HasCompleteEFX v) → m ≤ n + 4 := by
    intro H
    by_contra hlt
    obtain ⟨v, hv, hno⟩ := hamm n m hn (by omega)
    exact hno (H v hv)
  exact ⟨⟨fun H => bwd (fun v hv => H v (cc v hv).1 (cc v hv).2.1), fun hm => fwd hm⟩,
    ⟨fun H => bwd (fun v hv => H v (cc v hv).1 (cc v hv).2.1 (cc v hv).2.2), fun hm v hv hnn _ => fwd hm v hv hnn⟩,
    ⟨bwd, fun hm v hv => fwd hm v (cc v hv).1 (cc v hv).2.1⟩⟩


