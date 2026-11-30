-- Prove2me | solution 1 for GlobalTheory.ResidueSpanLift.mem_smul_top_of_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:07:15.877875+00:00
-- url     : https://prove2.me/submissions/a0cbfd28-8e23-499d-bbc0-9e0214aef630

import Mathlib
import Definitions.hex_5f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanEqTopOfSpanResidueEqTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ResidueSpanLift
open IsLocalRing
namespace GlobalTheory.ResidueSpanLift
theorem _root_.solution {O : Type} [CommRing O] {a : ℕ} (I : Ideal O)
    (X : Matrix (Fin a) (Fin a) O) (h : ∀ i j, X i j ∈ I) :
    X ∈ I • (⊤ : Submodule O (Matrix (Fin a) (Fin a) O)) := by
  rw [Matrix.matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : O) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem_smul (h i j) Submodule.mem_top
end GlobalTheory.ResidueSpanLift
