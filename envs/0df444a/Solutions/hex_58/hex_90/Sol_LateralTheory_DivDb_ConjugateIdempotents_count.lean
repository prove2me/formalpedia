-- Prove2me | solution 1 for LateralTheory.DivDb.ConjugateIdempotents.count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:52:40.713152+00:00
-- url     : https://prove2.me/submissions/8c1c6d25-f062-408a-82fc-7ee07da92ab1

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_05.hex_77.Def_Development_EtaleCohomology_DivisorCycles_ConjugateIdempotents
import Theorems.hex_38.hex_15.Thm_LateralTheory_DivDb_ConjugateIdempotents_trace_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ConjugateIdempotents
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.ConjugateIdempotents
theorem _root_.solution (A : Subalgebra C (Mat C N)) [CharZero C] (p q : Fin n → Mat C N) (hp : Sys p) (hq : Sys q)
    (Q : Fin n → Finset (Fin n)) (hQd : ∀ j k, j ∈ Q k ↔ Iso A (q j) (p k))
    (hF1 : ∀ j k, ¬ Iso A (q j) (p k) → q j * p k = 0)
    (hQ : ∀ j k k', j ∈ Q k → j ∈ Q k' → Q k = Q k') (hne : ∀ k, (Q k).Nonempty) (k0 : Fin n) :
    (Finset.univ.filter (fun k => Q k = Q k0)).card = (Q k0).card := by
  classical
  have htr : ∀ j k, Iso A (q j) (p k) → (q j).trace = (p k).trace := by
    rintro j k ⟨α, -, β, -, e, f, -, -⟩
    rw [← e, ← f, Matrix.trace_mul_comm]
  have hsum : ∑ k ∈ Finset.univ.filter (fun k => Q k = Q k0), p k = ∑ j ∈ Q k0, q j := by
    calc ∑ k ∈ Finset.univ.filter (fun k => Q k = Q k0), p k
        = ∑ j, q j * ∑ k ∈ Finset.univ.filter (fun k => Q k = Q k0), p k := by
          rw [← Finset.sum_mul, hq.1.complete, one_mul]
      _ = ∑ j, if j ∈ Q k0 then q j else 0 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          split_ifs with hj
          · rw [Finset.mul_sum, Finset.sum_subset (Finset.subset_univ _), ← Finset.mul_sum,
              hp.1.complete, mul_one]
            intro k _ hk
            apply hF1
            intro hR
            apply hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hQ j k k0 ((hQd j k).2 hR) hj
          · rw [Finset.mul_sum]
            refine Finset.sum_eq_zero (fun k hk => hF1 j k ?_)
            intro hR
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            apply hj
            rw [← hk]
            exact (hQd j k).2 hR
      _ = ∑ j ∈ Q k0, q j := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  have ht := congrArg Matrix.trace hsum
  rw [Matrix.trace_sum, Matrix.trace_sum] at ht
  obtain ⟨j0, hj0⟩ := hne k0
  have h1 : ∀ k ∈ Finset.univ.filter (fun k => Q k = Q k0), (p k).trace = (p k0).trace := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have : j0 ∈ Q k := by rw [hk]; exact hj0
    rw [← htr j0 k ((hQd j0 k).1 this), htr j0 k0 ((hQd j0 k0).1 hj0)]
  have h2 : ∀ j ∈ Q k0, (q j).trace = (p k0).trace := fun j hj => htr j k0 ((hQd j k0).1 hj)
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at ht
  have t0 := trace_ne_zero (p k0) (hp.1.idem k0) (hp.2 k0)
  exact_mod_cast mul_right_cancel₀ t0 ht
end LateralTheory.DivDb.ConjugateIdempotents
