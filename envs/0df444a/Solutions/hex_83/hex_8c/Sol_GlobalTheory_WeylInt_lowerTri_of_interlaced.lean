-- Prove2me | solution 1 for GlobalTheory.WeylInt.lowerTri_of_interlaced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T22:16:54.685805+00:00
-- url     : https://prove2.me/submissions/453f6460-b899-4995-88dc-81d49464a43e

import Mathlib
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LowerTriIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.WeylInt
open Formalism.GradedWeylDivisibility
namespace GlobalTheory.WeylInt
theorem _root_.solution {r n : ℕ} {m : Fin r × Fin n →₀ ℕ} (h : Interlaced m) : LowerTri m := by
  have key : ∀ (k : ℕ) (hk : k < n) (a : Fin r), a.val < k → m (a, ⟨k, hk⟩) = 0 := by
    intro k
    induction k with
    | zero => intro hk a ha; omega
    | succ k ih =>
      intro hk a ha
      have h1 := h ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl a
      have h2 : (∑ b : Fin r with b < a, m (b, ⟨k, by omega⟩)) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ih _ b ?_
        have : b.val < a.val := (Finset.mem_filter.mp hb).2
        omega
      rw [h2] at h1
      have h3 : m (a, ⟨k + 1, hk⟩) ≤ ∑ b : Fin r with b ≤ a, m (b, ⟨k + 1, hk⟩) :=
        Finset.single_le_sum (f := fun b : Fin r => m (b, ⟨k + 1, hk⟩)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
      omega
  intro a s has
  exact key s.val s.2 a has
end GlobalTheory.WeylInt
