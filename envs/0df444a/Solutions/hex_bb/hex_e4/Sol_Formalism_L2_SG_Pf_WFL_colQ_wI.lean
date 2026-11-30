-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.colQ_wI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:40:26.362277+00:00
-- url     : https://prove2.me/submissions/4d9024aa-d168-4d53-a04b-16727512c7cf

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Theorems.hex_97.hex_74.Thm_Formalism_L2_SG_Pf_WFL_wI_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants
open scoped InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
variable (e f : Fin r → Fin (2 * r + k + 1) → ℂ) (wf : Fin k → Fin (2 * r + k + 1) → ℂ)
  (z0 : Fin (2 * r + k + 1) → ℂ)
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (c : Fin (k + 1)) (hc : c.val < k) : colQ e f wf z0 (wI k r c) = wf ⟨c.val, hc⟩ := by
  unfold colQ
  rw [dif_neg (by rw [wI_val]; omega), dif_pos (by rw [wI_val]; omega)]
  congr 1; apply Fin.ext; show r + c.val - r = c.val; omega
end Formalism.L2.SG.Pf.WFL
