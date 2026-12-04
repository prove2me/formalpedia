-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.BI.inv_last_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:12:04.320357+00:00
-- url     : https://prove2.me/submissions/74bb3996-d292-495e-adbd-04647f522745

import Mathlib
import Definitions.hex_a6.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeA
import Definitions.hex_42.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountOfIso
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.PCount.BI
open Matrix
variable {E : Type} [CommRing E] {m : ℕ} (Zm : Matrix (Fin (m + 1)) (Fin (m + 1)) E)
namespace Formalism.L2.SG.Pf.PCount.BI
theorem _root_.solution (hZ : IsUnit Zm.det) :
    Zm⁻¹ (Fin.last m) (Fin.last m) = Ring.inverse Zm.det * (hd Zm).det := by
  rw [inv_def, Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, smul_eq_mul]
  have e : ((-1 : E) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ))) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [e, one_mul]
  rfl
end Formalism.L2.SG.Pf.PCount.BI
