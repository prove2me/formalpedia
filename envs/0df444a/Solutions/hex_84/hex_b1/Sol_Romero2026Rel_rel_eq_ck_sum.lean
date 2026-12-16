-- Prove2me | solution 1 for Romero2026Rel.rel_eq_ck_sum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:25:32.024367+00:00
-- url     : https://prove2.me/submissions/eee2cf78-52ad-47fd-84eb-0032746ea66b

import Definitions.hex_54.hex_13.Def_Romero2026Rel_Defs
import Mathlib
namespace Romero2026Rel

open Set Filter Topology

theorem _root_.solution {V : Type*} (S : Finset (Finset (Sym2 V))) (G : SimpleGraph V) (p : ℝ) :
    relΩ S G p = ∑ k ∈ Finset.range (S.card + 1), (ck S G k : ℝ) * (1 - p) ^ k * p ^ (S.card - k) := by
  classical
  unfold relΩ ck
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (S.card + 1)) (fun A hA => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.1 hA))))]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.powersetCard_eq_filter, ← Finset.sum_filter]
  rw [Finset.sum_congr rfl (g := fun _ => (1-p)^k * p^(S.card-k)), Finset.sum_const, nsmul_eq_mul, mul_assoc]
  intro A hA
  rw [(Finset.mem_powersetCard.1 (Finset.mem_filter.1 hA).1).2]

end Romero2026Rel

