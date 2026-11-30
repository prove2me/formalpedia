-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.derivative_word_intertwiner_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:27:40.331588+00:00
-- url     : https://prove2.me/submissions/e13a4f5f-b78f-4be7-bb8c-b9327b52a75c

import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
import Theorems.hex_2a.hex_39.Thm_Formalism_MainNotions_LeviCoordinates_exp_lie_algebra_mem_unitary
import Theorems.hex_d3.hex_44.Thm_Formalism_MainNotions_LeviCoordinates_intertwiner_symm_apply
import Theorems.hex_d8.hex_69.Thm_Formalism_MainNotions_LeviCoordinates_deriv_isometry_symm_zero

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
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (σ : CayleySignature.Mat k r → (H →L[ℂ] H)) (σ' : CayleySignature.Mat k r → (H' →L[ℂ] H')) (U : H ≃ₗᵢ[ℂ] H')
    (hU : ∀ g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ∀ x, U (σ g x) = σ' g (U x))
    (w : List (CayleySignature.Mat k r)) (hw : ∀ X ∈ w, InLieHpk k r X) (x' : H') :
    dsigW (k := k) (r := r) σ w (U.symm x') = U.symm (dsigW (k := k) (r := r) σ' w x') := by
  induction w with
  | nil => rfl
  | cons X w ih =>
    have ihw := ih (fun Y hY => hw Y (List.mem_cons_of_mem _ hY))
    show dsig σ X (dsigW σ w (U.symm x')) = U.symm (dsig σ' X (dsigW σ' w x'))
    rw [ihw]
    unfold dsig
    rw [← deriv_isometry_symm_zero U]
    congr 1
    funext t
    exact intertwiner_symm_apply σ σ' U hU _ (exp_lie_algebra_mem_unitary k r X (hw X List.mem_cons_self) t) _
end Formalism.MainNotions.LeviCoordinates
