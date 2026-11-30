-- Prove2me | solution 1 for GlobalTheory.AdelicU.normInf_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:29:04.621135+00:00
-- url     : https://prove2.me/submissions/00a17a62-2bdd-4b5d-8458-3b1174737318

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_4f.hex_f1.Thm_GlobalTheory_AdelicU_opNorm_mul_le
import Theorems.hex_09.hex_40.Thm_GlobalTheory_AdelicU_normInf_le_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable (w : InfinitePlace F)
variable {F w}
variable (F w)
namespace GlobalTheory.AdelicU
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] (x y : Matrix n n (w.Completion ⊗[F] E)) :
    normInf F w (x * y) ≤ normInf F w x * normInf F w y := (normInf_le_iff F w).2 fun τ => by
  rw [Matrix.map_mul]
  exact (opNorm_mul_le _ _).trans (mul_le_mul' ((normInf_le_iff F w).1 le_rfl τ) ((normInf_le_iff F w).1 le_rfl τ))
end GlobalTheory.AdelicU
