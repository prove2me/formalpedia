-- Prove2me | solution 1 for GlobalTheory.CMVal.ObjModel.prod_normSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:03:21.200076+00:00
-- url     : https://prove2.me/submissions/ffbc928b-33ae-41d5-882b-051e33b0b308

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ObjModel
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I]
namespace GlobalTheory.CMVal.ObjModel
theorem _root_.solution [IsTotallyComplex E] {φ : I → E →+* ℂ} (h : IsCMType φ) (x : E) :
    ∏ i, ‖φ i x‖ ^ 2 = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  have h1 := InfinitePlace.prod_eq_abs_norm x
  push_cast at h1
  rw [← h1]
  refine Fintype.prod_bijective (fun i => InfinitePlace.mk (φ i)) ⟨fun i j hij => ?_, fun w => ?_⟩ _ _ fun i => ?_
  · obtain ⟨l, -, hl⟩ := h (φ i)
    have h2 := InfinitePlace.mk_eq_iff.1 hij.symm
    rw [hl i (Or.inl rfl), hl j (h2.imp Eq.symm Eq.symm)]
  · obtain ⟨l, hl, -⟩ := h w.embedding
    refine ⟨l, ?_⟩
    rw [← w.mk_embedding]
    exact InfinitePlace.mk_eq_iff.2 (hl.imp Eq.symm Eq.symm)
  · rw [IsTotallyComplex.mult_eq, InfinitePlace.apply]
end GlobalTheory.CMVal.ObjModel
