-- Prove2me | solution 1 for GlobalTheory.AdelicU.htOf_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:01:43.480981+00:00
-- url     : https://prove2.me/submissions/6ab2bf85-d504-4e8b-9968-be364c0217f1

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_ae.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOrConjOfPlaceOf
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Definitions.hex_4a.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyNormFinLeOne
import Theorems.hex_90.hex_f1.Thm_GlobalTheory_AdelicU_one_le_htOf
import Theorems.hex_3d.hex_ac.Thm_GlobalTheory_AdelicU_le_htOf
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_AdelicU_inv_le_htOf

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
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.AdelicU
theorem _root_.solution {N : Matrix n n A → ℝ≥0} (hN : ∀ a b, N (a * b) ≤ N a * N b) (g h : GL n A) :
    htOf N (g * h) ≤ htOf N g * htOf N h := by
  show max 1 (max (N ((g * h : GL n A) : Matrix n n A)) (N (((g * h)⁻¹ : GL n A) : Matrix n n A))) ≤ _
  refine max_le (one_le_mul_of_one_le_of_one_le (one_le_htOf N g) (one_le_htOf N h)) (max_le ?_ ?_)
  · rw [Units.val_mul]
    exact (hN _ _).trans (mul_le_mul' (le_htOf N g) (le_htOf N h))
  · rw [mul_inv_rev, Units.val_mul, mul_comm (htOf N g)]
    exact (hN _ _).trans (mul_le_mul' (inv_le_htOf N h) (inv_le_htOf N g))
end GlobalTheory.AdelicU
