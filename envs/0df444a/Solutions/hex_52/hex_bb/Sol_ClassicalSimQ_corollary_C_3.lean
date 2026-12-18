-- Prove2me | solution 1 for ClassicalSimQ.corollary_C_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:39:52.529257+00:00
-- url     : https://prove2.me/submissions/3691a427-a456-4f80-8b09-8766a793e628
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_11.hex_b7.Def_ClassicalSimQ_BellSim
import Definitions.hex_12.hex_23.Def_ObliviousRSP_maxEnt
import Definitions.hex_48.hex_99.Def_ClassicalSimQ_Ccl
import Theorems.hex_cf.hex_c9.Thm_ClassicalSimQ_proposition_C_2
import Theorems.hex_af.hex_41.Thm_ClassicalSimQ_theorem_B_1

open ClassicalSimQ
universe u

/-- **Corollary C.3** (infinite cost for maximally entangled ququarts; de Gois, Santos and Vieira,
arXiv:2609.04182v1, p. 35). The local measurement statistics of the maximally entangled ququart
state `|Φ₄⟩` (all finite-outcome local POVMs, Definition A.3) do not admit a classical simulation
with any finite message dimension. -/
theorem solution (dC : ℕ) : ¬ SimBell.{u} 4 4 dC (ObliviousRSP.maxEnt (Fin 4)) := by
  intro h
  obtain ⟨dC', _, hS⟩ := proposition_C_2.{u} 4 (by norm_num) dC h
  have hle : Ccl.{u} 4 ≤ (dC' : ℕ∞) := sInf_le ⟨dC', rfl, hS⟩
  rw [theorem_B_1.{u}.1, top_le_iff] at hle
  exact ENat.natCast_ne_top dC' hle
