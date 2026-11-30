-- Prove2me | solution 1 for GlobalTheory.PolarU.Conj.polJ_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:59:22.559805+00:00
-- url     : https://prove2.me/submissions/683576f0-5de3-40bd-b2a1-fc2363790222

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariant
import Theorems.hex_42.hex_1c.Thm_GlobalTheory_PolarU_Conj_submatrix_mul_of_left
import Theorems.hex_fe.hex_f9.Thm_GlobalTheory_PolarU_Conj_submatrix_mul_of_right
import Theorems.hex_bf.hex_47.Thm_GlobalTheory_PolarU_Conj_kron_noMix
import Theorems.hex_0a.hex_eb.Thm_GlobalTheory_PolarU_Conj_kron_mul_eq_one
import Theorems.hex_06.hex_e0.Thm_GlobalTheory_PolarU_Conj_sinhcAd_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU GlobalTheory.PolarU.Conj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open scoped Kronecker
variable {p q : ℕ}
namespace GlobalTheory.PolarU.Conj
theorem _root_.solution (p q : ℕ) (k k' Y : Mat p q) (h : k * k' = 1) (hk : IsKC k) (hk' : IsKC k') :
    polJ (k * Y * k') = polJ Y := by
  unfold polJ
  rw [sinhcAd_conj h]
  have hK : ∀ i j : Ix p q × Ix p q, ¬ sameBlock i.1 i.2 → ¬ ¬ sameBlock j.1 j.2 →
      (k ⊗ₖ k'ᵀ) i j = 0 := fun i j hi hj => kron_noMix hk hk' i j (by tauto)
  have hK' : ∀ i j : Ix p q × Ix p q, ¬ ¬ sameBlock i.1 i.2 → ¬ sameBlock j.1 j.2 →
      (k' ⊗ₖ kᵀ) i j = 0 := fun i j hi hj => kron_noMix hk' hk i j (by tauto)
  have e1 : ((k ⊗ₖ k'ᵀ) * sinhcAd Y * (k' ⊗ₖ kᵀ)).submatrix (Subtype.val : PIx p q → _)
      Subtype.val = ((k ⊗ₖ k'ᵀ) * sinhcAd Y).submatrix (Subtype.val : PIx p q → _) Subtype.val *
        (k' ⊗ₖ kᵀ).submatrix Subtype.val Subtype.val :=
    submatrix_mul_of_right (fun ab : Ix p q × Ix p q => ¬ sameBlock ab.1 ab.2) _ _ hK'
  have e2 : ((k ⊗ₖ k'ᵀ) * sinhcAd Y).submatrix (Subtype.val : PIx p q → _) Subtype.val =
      (k ⊗ₖ k'ᵀ).submatrix (Subtype.val : PIx p q → _) Subtype.val *
        (sinhcAd Y).submatrix Subtype.val Subtype.val :=
    submatrix_mul_of_left (fun ab : Ix p q × Ix p q => ¬ sameBlock ab.1 ab.2) _ _ hK
  have e3 : ((k ⊗ₖ k'ᵀ) * (k' ⊗ₖ kᵀ)).submatrix (Subtype.val : PIx p q → _) Subtype.val =
      (k ⊗ₖ k'ᵀ).submatrix (Subtype.val : PIx p q → _) Subtype.val *
        (k' ⊗ₖ kᵀ).submatrix Subtype.val Subtype.val :=
    submatrix_mul_of_left (fun ab : Ix p q × Ix p q => ¬ sameBlock ab.1 ab.2) _ _ hK
  rw [kron_mul_eq_one h, Matrix.submatrix_one _ Subtype.val_injective] at e3
  have e5 := congrArg Matrix.det e3
  rw [Matrix.det_one, Matrix.det_mul] at e5
  rw [e1, e2, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← e5, one_mul]
end GlobalTheory.PolarU.Conj
