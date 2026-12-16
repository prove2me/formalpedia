-- Prove2me | solution 1 for Romero2026Rel.lemma_rel_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:24:02.531092+00:00
-- url     : https://prove2.me/submissions/d1300df8-6ddd-49b5-a6cc-bee94bd1456d

import Definitions.hex_54.hex_13.Def_Romero2026Rel_Defs
import Mathlib
namespace Romero2026Rel

open Set Filter Topology

theorem _root_.solution {V : Type*} (S : Finset (Finset (Sym2 V))) (G : SimpleGraph V) :
    ∃ q : Polynomial ℝ, ∀ p : ℝ, relΩ S G p = q.eval p := by
  classical
  refine ⟨∑ k ∈ Finset.range (S.card + 1), Polynomial.C (ck S G k : ℝ) * (1 - Polynomial.X) ^ k * Polynomial.X ^ (S.card - k), fun p => ?_⟩
  have key : relΩ S G p = ∑ k ∈ Finset.range (S.card + 1), (ck S G k : ℝ) * (1 - p) ^ k * p ^ (S.card - k) := by
    unfold relΩ ck
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (S.card + 1)) (fun A hA => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 hA))))]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.powersetCard_eq_filter, ← Finset.sum_filter]
    rw [Finset.sum_congr rfl (g := fun _ => (1-p)^k * p^(S.card-k)), Finset.sum_const, nsmul_eq_mul, mul_assoc]
    intro A hA
    rw [(Finset.mem_powersetCard.1 (Finset.mem_filter.1 hA).1).2]
  rw [key, Polynomial.eval_finset_sum]
  simp

end Romero2026Rel

