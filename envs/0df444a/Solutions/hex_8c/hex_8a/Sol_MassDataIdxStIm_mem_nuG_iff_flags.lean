-- Prove2me | solution 1 for MassDataIdxStIm.mem_nuG_iff_flags
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:01:44.634163+00:00
-- url     : https://prove2.me/submissions/be933ebc-211d-4b40-947c-fa0c6788f241

import Definitions.hex_8b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_RowFlagIff
import Definitions.hex_ba.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParUniIffFlags
import Theorems.hex_64.hex_66.Thm_MassDataIdxStIm_par_uni_iff_flags
import Theorems.hex_cb.hex_4b.Thm_MassDataIdxStIm_colFlag_iff
import Theorems.hex_c5.hex_f6.Thm_MassDataIdxStIm_rowFlag_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxStIm
open Matrix Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni isUpUni_inv isUpUni_det)
variable {K : Type} [Field K] {r k : ℕ}
namespace MassDataIdxStIm
theorem _root_.solution (g : GL (Idx r k) K) :
    g ∈ nuG K r k ↔ ColFlag (g : Matrix (Idx r k) (Idx r k) K) ∧ ColW (g : Matrix (Idx r k) (Idx r k) K) ∧
      RowFlag ((g⁻¹ : GL (Idx r k) K) : Matrix (Idx r k) (Idx r k) K) := by
  rw [colFlag_iff, rowFlag_iff]
  exact par_uni_iff_flags _ _ (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
end MassDataIdxStIm
