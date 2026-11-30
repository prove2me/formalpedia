-- Prove2me | solution 1 for NRR.EMP.VariableBody.isClosed_graph_of_isClosed_relation_of_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:25.722691+00:00
-- url     : https://prove2.me/submissions/94b94db1-42a5-4c7e-8011-49526eda7827

import Mathlib
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph

set_option autoImplicit true
open NRR NRR.EMP NRR.EMP.VariableBody
namespace NRR.EMP.VariableBody
theorem _root_.solution
    {D Y : Type*} [TopologicalSpace D] [TopologicalSpace Y]
    (R : Set (D × Y)) (hR : IsClosed R)
    (f : D → Y)
    (hf : ∀ d, R (d, f d))
    (huniq : ∀ d y, R (d, y) → y = f d) :
    IsClosed {z : D × Y | z.2 = f z.1} := by
  have hset : {z : D × Y | z.2 = f z.1} = R := by
    ext z
    obtain ⟨d, y⟩ := z
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => h ▸ hf d, fun h => huniq d y h⟩
  rw [hset]; exact hR
end NRR.EMP.VariableBody
