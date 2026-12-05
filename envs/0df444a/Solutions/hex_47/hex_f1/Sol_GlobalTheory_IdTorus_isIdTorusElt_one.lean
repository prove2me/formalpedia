-- Prove2me | solution 1 for GlobalTheory.IdTorus.isIdTorusElt_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:05:04.07826+00:00
-- url     : https://prove2.me/submissions/776bff2b-a21d-4bf3-b877-a0e0585956cd

import Mathlib
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
open GlobalTheory GlobalTheory.IdTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (X Y : Matrix (Fin n) (Fin r) E)
theorem solution : IsIdTorusElt σ J X Y 1 1 := by
  refine ⟨?_, ?_, fun z _ => ?_⟩ <;> simp
