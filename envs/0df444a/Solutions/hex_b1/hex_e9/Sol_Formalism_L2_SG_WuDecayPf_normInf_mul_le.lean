-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.normInf_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:56:28.526112+00:00
-- url     : https://prove2.me/submissions/71509ac7-77e7-4085-a782-dccf593eabdb

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_53.hex_6d.Thm_P2M_Formalism_L2_SG_WuDecayPf_uMat_mul__3b8edb87d747
import Theorems.hex_2d.hex_78.Thm_Formalism_L2_SG_WuDecayPf_opn_mul_le
import Theorems.hex_da.hex_e4.Thm_Formalism_L2_SG_WuDecayPf_opn_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.WuDecayPf
theorem _root_.solution (a b : X.B.I.Ginf) : normInf X (a * b) ≤ normInf X a * normInf X b := by
  unfold normInf
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun v _ => opn_nonneg _) (fun v _ => ?_)
  show opn (uMat (a v * b v)) ≤ _
  rw [uMat_mul']
  exact opn_mul_le _ _
end Formalism.L2.SG.WuDecayPf
