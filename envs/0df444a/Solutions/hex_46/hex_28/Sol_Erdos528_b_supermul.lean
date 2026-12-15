-- Prove2me | solution 1 for Erdos528.b_supermul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:33:38.93749+00:00
-- url     : https://prove2.me/submissions/af889f5a-cbb2-4f54-a62e-5d05696be71e

import Mathlib
import Definitions.hex_93.hex_b5.Def_E528_Basic
import Theorems.hex_4c.hex_f8.Thm_Erdos528_IsBridge_append

section
open Finset Filter Topology

namespace Erdos528

variable {k : ℕ}

section Cut

variable {m n : ℕ}

end Cut

section Bridges

lemma left_append {m n : ℕ} (t : Fin m → Step k) (u : Fin n → Step k) :
    left (Fin.append t u) = t := by
  funext j; simp [left]

lemma right_append {m n : ℕ} (t : Fin m → Step k) (u : Fin n → Step k) :
    right (Fin.append t u) = u := by
  funext j; simp [right]

end Bridges

end Erdos528
end

open Finset Filter Topology
open Erdos528
variable {k : ℕ}
theorem solution (i : Fin k) (m n : ℕ) : b i m * b i n ≤ b i (m + n) := by
  unfold b
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => Fin.append p.1 p.2) ?_ ?_
  · rintro ⟨t, u⟩ h
    simp only [bridges, coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
      Set.mem_ofPred_eq] at h
    simpa [bridges] using h.1.append h.2
  · rintro ⟨t, u⟩ _ ⟨t', u'⟩ _ h
    simp only at h
    have h1 := left_append t u; have h2 := right_append t u
    rw [h] at h1 h2
    rw [left_append] at h1; rw [right_append] at h2
    rw [h1, h2]
