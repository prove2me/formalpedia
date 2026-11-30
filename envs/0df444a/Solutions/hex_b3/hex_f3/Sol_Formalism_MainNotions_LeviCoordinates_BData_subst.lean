-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:08:23.358329+00:00
-- url     : https://prove2.me/submissions/b36d9e59-88f8-4b6e-badb-cac5d1744482

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_58.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_IdempotentTranslateMeasurable
import Theorems.hex_ad.hex_72.Thm_Formalism_MainNotions_LeviCoordinates_BData_idempotent_translate_left
import Theorems.hex_5d.hex_d5.Thm_Formalism_MainNotions_LeviCoordinates_BData_ae_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}
namespace Formalism.MainNotions.LeviCoordinates.BData
theorem _root_.solution (hX : X.Hyp) (B : X.H → X.Vp) (χ : Mat X.k X.r → ℝ) (x : Mat X.k X.r) {g : Mat X.k X.r}
    (hg : g ∈ X.G) :
    (fun y => X.E2 g (Matrix.of (Formalism.QuantumDeterminants.lmulM g y)) • X.Φ B χ (x * Matrix.of (Formalism.QuantumDeterminants.lmulM g y))) =ᵐ[X.μG]
      fun y => X.e (Matrix.of y) • X.Φ B χ (x * g * Matrix.of y) := by
  filter_upwards [ae_mem hX] with y hy
  have e1 : Matrix.of (Formalism.QuantumDeterminants.lmulM g y) = g * Matrix.of y := rfl
  rw [e1, idempotent_translate_left hX hg hy, Matrix.mul_assoc]
end Formalism.MainNotions.LeviCoordinates.BData
