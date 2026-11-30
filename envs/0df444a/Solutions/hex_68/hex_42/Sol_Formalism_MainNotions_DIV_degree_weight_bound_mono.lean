-- Prove2me | solution 1 for Formalism.MainNotions.DIV.degree_weight_bound_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:25:58.097487+00:00
-- url     : https://prove2.me/submissions/8b2ef58d-b3a2-419a-a0b1-6932c8b6e967

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
import Theorems.hex_e7.hex_ae.Thm_Formalism_MainNotions_loss_bound_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.DIV
theorem _root_.solution {C C' : ℝ} (hC : C ≤ C') (h : LocalQuadraticParts.adm11 D L C) : LocalQuadraticParts.adm11 D L C' := by
  have hB := mul_le_mul_of_nonneg_right hC (Formalism.MainNotions.loss_bound_nonneg L)
  exact fun u j hj => ⟨(h u j hj).1.trans hB, (h u j hj).2.trans hB⟩
end Formalism.MainNotions.DIV
