-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.sig_esI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:25:57.29385+00:00
-- url     : https://prove2.me/submissions/c34a8fcf-e8e6-453c-99ec-531a4ec7f62f

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Theorems.hex_15.hex_a2.Thm_Formalism_L2_SG_Pf_WFL_esI_val
import Theorems.hex_37.hex_0a.Thm_Formalism_QuantumDeterminants_GBasic_sig_hi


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
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (a : Fin r) : (GBasic.sig k r (esI k r a)).val = a.val := by
  rw [GBasic.sig_hi _ _ _ (by rw [esI_val]; have := a.isLt; omega), esI_val]; have := a.isLt; omega
end Formalism.L2.SG.Pf.WFL
