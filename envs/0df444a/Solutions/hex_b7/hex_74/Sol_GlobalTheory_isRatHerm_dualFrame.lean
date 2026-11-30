-- Prove2me | solution 1 for GlobalTheory.isRatHerm_dualFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:21:47.740479+00:00
-- url     : https://prove2.me/submissions/ac108a1f-9fdd-4232-9d06-f88be1191dda

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_56.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualFormInvMemSubfield
import Theorems.hex_84.hex_35.Thm_GlobalTheory_dualForm_ringHom_inv
import Theorems.hex_d2.hex_cb.Thm_GlobalTheory_dualForm_inv_mem_subfield

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (K : Type) [Field K] [NumberField K] [StarRing K] (K0 : Subfield K)
    (n : ℕ) (H : Matrix (Fin n) (Fin n) K) (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ) :
    IsRatHerm K0 H X → IsRatHerm K0 (H⁻¹)ᵀ (Formalism.HN.dualFrame X) := by
  rintro ⟨hK0, hX⟩
  refine ⟨fun i j => dualForm_inv_mem_subfield K0 H hK0 j i, fun v => ?_⟩
  obtain ⟨hu, hm⟩ := hX v
  have huT : IsUnit ((X v)ᵀ).det := by rwa [Matrix.det_transpose]
  have hD : Formalism.HN.dualFrame X v = ((X v)ᵀ)⁻¹ := rfl
  rw [hD]
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_nonsing_inv]
    exact huT.ringInverse
  · rw [Matrix.nonsing_inv_nonsing_inv _ huT, Matrix.transpose_map,
      dualForm_ringHom_inv, ← hm, Matrix.mul_inv_rev, Matrix.conjTranspose_nonsing_inv,
      Matrix.nonsing_inv_nonsing_inv _ hu, Matrix.transpose_mul]
    have hcu : IsUnit (X v)ᴴ.det := by rw [Matrix.det_conjTranspose]; exact hu.star
    rw [Matrix.nonsing_inv_nonsing_inv _ hcu]
    congr 1
end GlobalTheory
