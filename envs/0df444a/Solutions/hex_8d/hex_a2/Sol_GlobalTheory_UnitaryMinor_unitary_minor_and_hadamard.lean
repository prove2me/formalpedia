-- Prove2me | solution 1 for GlobalTheory.UnitaryMinor.unitary_minor_and_hadamard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:47:17.168019+00:00
-- url     : https://prove2.me/submissions/0754506d-1611-4567-8e8a-fb27ddcacf70

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_16.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsOrthonormalOfLinearIndependent
import Definitions.hex_9f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMinorLeOneAndHadamardColumns
import Theorems.hex_cf.hex_15.Thm_GlobalTheory_UnitaryMinor_norm_det_submatrix_le_one
import Theorems.hex_87.hex_84.Thm_GlobalTheory_Hadamard_norm_det_sq_le_prod_col


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.UnitaryMinor
namespace GlobalTheory.UnitaryMinor
theorem _root_.solution :
    (∀ (n s : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) (I J : Fin s → Fin n),
      ‖(u.1.submatrix I J).det‖ ≤ 1) ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ),
      ‖M.det‖ ^ 2 ≤ ∏ j, ∑ i, ‖M i j‖ ^ 2 :=
  ⟨norm_det_submatrix_le_one, fun _ _ _ M => GlobalTheory.Hadamard.norm_det_sq_le_prod_col M⟩
end GlobalTheory.UnitaryMinor
