-- Prove2me | solution 1 for GlobalTheory.OmegaTwistLaw.det_topL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:15:29.785671+00:00
-- url     : https://prove2.me/submissions/30914199-9979-423a-8e15-b3b93150aca0

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistPlacesLocalDatumBlockTriangularLaw
import Theorems.hex_f6.hex_49.Thm_GlobalTheory_OmegaTwistLaw_topL_eq
import Theorems.hex_7d.hex_d2.Thm_GlobalTheory_OmegaTwistLaw_topL_mul
import Theorems.hex_f1.hex_f1.Thm_GlobalTheory_OmegaTwistLaw_lowZero_of_mem
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.OmegaTwistLaw
variable {κ : Type} [CommRing κ]
namespace GlobalTheory.OmegaTwistLaw
theorem _root_.solution {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) {gS : GL (Fin a) κ} {gT : GL (Fin b) κ}
    (hS : gS ∈ blockTri (blk2 r)) (hT : gT ∈ blockTri (blk2 r)) {y : Matrix (Fin b) (Fin a) κ} (hy : LowZero r y) :
    (topL r ((gT⁻¹).val * y * gS.val)).det =
      ((Matrix.GeneralLinearGroup.det (upperLeftBlock hb gT))⁻¹ * Matrix.GeneralLinearGroup.det (upperLeftBlock ha gS) : κˣ) *
        (topL r y).det := by
  have hTi : gT⁻¹ ∈ blockTri (blk2 r) := inv_mem hT
  have hinv : upperLeftBlock hb gT⁻¹ = (upperLeftBlock hb gT)⁻¹ := extendOne_inv (blkR hb) hT
  rw [topL_mul ha hb ha ((gT⁻¹).val * y) (lowZero_of_mem hS), topL_mul ha hb hb (gT⁻¹).val hy,
    Matrix.det_mul, Matrix.det_mul, topL_eq ha ha gS.val, topL_eq hb hb (gT⁻¹).val, ← upper_block_val_submatrix ha hS,
    ← upper_block_val_submatrix hb hTi, hinv, ← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply,
    map_inv, Units.val_mul]
  ring
end GlobalTheory.OmegaTwistLaw
