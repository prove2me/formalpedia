-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.Qi_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:05:46.351196+00:00
-- url     : https://prove2.me/submissions/c2c3b994-c3a2-4cd3-970c-37967098ae36

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Theorems.hex_45.hex_22.Thm_Formalism_L2_SG_Pf_WFL_colQ_esI
import Theorems.hex_9b.hex_dd.Thm_Formalism_L2_SG_Pf_WFL_Qi_mulVec_col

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
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (hF : IsFrameJ ε e f wf z0) (b : Fin r) : Qi ε e f wf z0 *ᵥ f b = bvec (esI k r b) := by
  rw [← colQ_esI e f wf z0 b, Qi_mulVec_col hF]
end Formalism.L2.SG.Pf.WFL
