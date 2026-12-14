-- Prove2me | solution 1 for ReportDepSP.Honesty.truthful_fosd
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:17.846261+00:00
-- url     : https://prove2.me/submissions/c7d0e937-b3a1-413e-9801-c20151e08192

import Mathlib
import Definitions.hex_b1.hex_af.Def_ReportDepSP_Honesty_Setting

open Finset ReportDepSP.Honesty

theorem solution {n : ℕ} (P : (Fin n → Bool) → ℝ) (Rt : Equiv.Perm (Fin n))
    (hP0 : ∀ a, 0 ≤ P a) :
    ∀ k : Fin n, ∑ s ∈ Iic k, matchProb P Rt (Rt s) ≤ ∑ s ∈ Iic k, matchProb P 1 s := by
  intro k
  unfold matchProb
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  simp only [Equiv.symm_apply_apply]
  let A := (Iic k).filter fun s => a s = true
  by_cases hA : A.Nonempty
  · -- Only the best reported option in A can contribute on the left.
    obtain ⟨s, hs, hsmin⟩ := exists_min_image A Rt hA
    obtain ⟨hsk, hsa⟩ := mem_filter.mp hs
    refine le_trans (b := P a) ?_ ?_
    · rw [sum_eq_single_of_mem s hsk]
      · split
        · exact le_rfl
        · exact hP0 a
      · intro t htk hts
        apply if_neg
        rintro ⟨hta, hprior⟩
        have hlt : Rt s < Rt t :=
          lt_of_le_of_ne (hsmin t (mem_filter.mpr ⟨htk, hta⟩)) (Rt.injective.ne hts.symm)
        simpa [hsa] using hprior (Rt s) hlt
    · -- The least element of A is also the first attainable option overall.
      obtain ⟨m, hm, hmmin⟩ := exists_min_image A id hA
      obtain ⟨hmk, hma⟩ := mem_filter.mp hm
      have hprior : ∀ t : Fin n, t < m → a t = false := by
        intro t htm
        apply Bool.eq_false_iff.mpr
        intro hta
        have htk := mem_Iic.mpr (htm.le.trans (mem_Iic.mp hmk))
        exact htm.not_ge (hmmin t (mem_filter.mpr ⟨htk, hta⟩))
      refine le_trans ?_ (single_le_sum (fun t _ => ?_) hmk)
      · split
        · exact le_rfl
        · next h => exact (h ⟨hma, hprior⟩).elim
      · split
        · exact hP0 a
        · exact le_rfl
  · refine sum_le_sum fun s hs => ?_
    have hsa : a s ≠ true := fun h => hA ⟨s, mem_filter.mpr ⟨hs, h⟩⟩
    rw [if_neg (fun h => hsa h.1)]
    split
    · exact hP0 a
    · exact le_rfl
