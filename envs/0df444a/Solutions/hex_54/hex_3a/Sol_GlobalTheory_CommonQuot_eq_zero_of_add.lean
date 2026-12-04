-- Prove2me | solution 1 for GlobalTheory.CommonQuot.eq_zero_of_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:42:57.598047+00:00
-- url     : https://prove2.me/submissions/65ffb2cd-e119-4399-80cc-51a603c0d9f8

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.CommonQuot
theorem _root_.solution {A B : Submodule ℂ V} (h : A ⊓ B = ⊥) {x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (hxy : x + y = 0) : x = 0 ∧ y = 0 := by
  have hx' : x ∈ B := by
    rw [eq_neg_of_add_eq_zero_left hxy]; exact B.neg_mem hy
  have h0 : x = 0 := by
    have : x ∈ A ⊓ B := ⟨hx, hx'⟩
    rw [h] at this; exact (Submodule.mem_bot ℂ).1 this
  refine ⟨h0, ?_⟩
  rw [h0, zero_add] at hxy; exact hxy
end GlobalTheory.CommonQuot
