-- Prove2me | solution 1 for GlobalTheory.T.aeval_quantumDeterminant_intertwining
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:19:45.883401+00:00
-- url     : https://prove2.me/submissions/d0c45ce9-072b-4ba2-b38f-bb70e4202df1

import Mathlib
import Definitions.hex_9d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalQuantumDeterminantIntertwining
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_94.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalQuantumDeterminantIntertwiningStatement
import Theorems.hex_5f.hex_84.Thm_GlobalTheory_capelli_intertw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (M M' : Type) [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M'] (T : M →ₗ[ℂ] M') (n : ℕ) (X : Fin n → Fin n → Module.End ℂ M) (Y : Fin n → Fin n → Module.End ℂ M'), (∀ i j v, T (X i j v) = Y i j (T v)) → ∀ (u : ℂ) (p : Polynomial ℂ) (v : M), T (Polynomial.aeval (Formalism.REAL.qdet X u) p v) = Polynomial.aeval (Formalism.REAL.qdet Y u) p (T v) := by
  first | exact @GlobalTheory.capelli_intertw | exact GlobalTheory.capelli_intertw | (intros; apply GlobalTheory.capelli_intertw <;> assumption)
end _root_.GlobalTheory.T
