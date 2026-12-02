-- Prove2me | solution 1 for Formalism.L2.Pj.etKey
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:10:03.997281+00:00
-- url     : https://prove2.me/submissions/83469b5e-b11d-444f-86e0-db10f0cad483

import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_bd.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtDataPf
import Definitions.hex_67.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtPf
import Definitions.hex_8b.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArchPf
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ReciprocityTheory.ChartRestriction.G.I2
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace Formalism.L2.Pj
theorem _root_.solution {B ka ph : ℝ} (hB : 0 < B) (hk : 0 < ka) (hph : 0 < ph) :
    B * Real.log (ka * ph) ≤ (2 * Real.pi - 1) * ph + B * (Real.log (B * ka / (2 * Real.pi - 1)) - 1) := by
  have hc : 0 < 2 * Real.pi - 1 := by linarith [Real.pi_gt_three]
  have h1 : ka * ph = (B * ka / (2 * Real.pi - 1)) * ((2 * Real.pi - 1) * ph / B) := by
    field_simp
  rw [h1, Real.log_mul (div_pos (mul_pos hB hk) hc).ne' (div_pos (mul_pos hc hph) hB).ne']
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (mul_pos hc hph) hB)) hB.le
  have h3 : B * ((2 * Real.pi - 1) * ph / B) = (2 * Real.pi - 1) * ph := by
    field_simp
  linear_combination h2 + h3
end Formalism.L2.Pj
