-- Prove2me | solution 1 for GraphIsoTesting.FixedGraph.distance_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:42:30.660926+00:00
-- url     : https://prove2.me/submissions/6e8aa682-a940-4c7c-a010-082d49b55f72

import Mathlib
import Definitions.hex_53.hex_f6.Def_GraphIsoTesting_FixedGraph_ParityGadget
import Theorems.hex_f2.hex_1d.Thm_GraphIsoTesting_FixedGraph_repair_variable_roles
import Theorems.hex_69.hex_20.Thm_GraphIsoTesting_FixedGraph_repair_variable_gadgets
import Theorems.hex_8f.hex_13.Thm_GraphIsoTesting_FixedGraph_variable_preserving_distance

open GraphIsoTesting.FixedGraph

theorem solution :
    ∃ K : ℕ, K = (1 + 4 * 13)^2 ∧
      ∀ (m k : ℕ) (A : BinaryMatrix m k) (h : Sparse36 A)
        (b : Fin m → Bit) (π : Equiv.Perm (GadgetVertex m k)),
        imageDistance A b ≤ K * gadgetMismatch A h b π := by
  refine ⟨(1 + 4 * 13)^2, rfl, ?_⟩
  intro m k A h b π
  obtain ⟨μ, hμ, hμle⟩ := repair_variable_roles A h b π
  obtain ⟨ν, hν, hνle⟩ := repair_variable_gadgets A h b μ hμ
  have h1 := variable_preserving_distance A h b ν hν
  calc imageDistance A b ≤ gadgetMismatch A h b ν := h1
    _ ≤ (1 + 4 * 13) * gadgetMismatch A h b μ := hνle
    _ ≤ (1 + 4 * 13) * ((1 + 4 * 13) * gadgetMismatch A h b π) := Nat.mul_le_mul_left _ hμle
    _ = (1 + 4 * 13)^2 * gadgetMismatch A h b π := by ring
