-- Prove2me | solution 1 for GlobalTheory.AdelicLatMove.mulVec_mem_hatL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:47:00.503047+00:00
-- url     : https://prove2.me/submissions/12a0b9a0-eb71-4a39-9e64-9fc69bfe20ff

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.AdelicLatMove
variable {D : D7}
namespace GlobalTheory.AdelicLatMove
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) (EAf D))
    (Λ Λ' : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (β β' : GL (Fin n) (EAf D))
    (hβ : Formalism.L2.DIV.IsFrame β Λ) (hβ' : Formalism.L2.DIV.IsFrame β' Λ') (hM : β'.val = M * β.val)
    (x : Fin n → EAf D) (hx : x ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ) :
    M *ᵥ x ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ' := by
  rw [hβ' _]
  have e : (β'⁻¹).val * M = (β⁻¹).val := by
    have h1 : M = β'.val * (β⁻¹).val := by
      rw [hM, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    rw [h1, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, e]
  exact (hβ x).1 hx
end GlobalTheory.AdelicLatMove
