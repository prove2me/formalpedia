-- Prove2me | solution 1 for GlobalTheory.SpanOfResidue.mem_smul_top_of_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:04:02.227601+00:00
-- url     : https://prove2.me/submissions/012f4cca-2d60-418a-b9c6-f326f24933e4

import Mathlib
import Definitions.hex_5c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmulTopOfEntries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SpanOfResidue
namespace GlobalTheory.SpanOfResidue
theorem _root_.solution {A : Type} [CommRing A] {r : ℕ} (I : Ideal A)
    (d : Matrix (Fin r) (Fin r) A) (hd : ∀ i j, d i j ∈ I) :
    d ∈ I • (⊤ : Submodule A (Matrix (Fin r) (Fin r) A)) := by
  rw [Matrix.matrix_eq_sum_single d]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have h : Matrix.single i j (d i j) = d i j • Matrix.single i j (1 : A) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h]
  exact Submodule.smul_mem_smul (hd i j) Submodule.mem_top
end GlobalTheory.SpanOfResidue
