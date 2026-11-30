-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:28:31.531193+00:00
-- url     : https://prove2.me/submissions/14c452e7-b335-4ec1-a48f-786e0d7da969

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Theorems.hex_55.hex_f0.Thm_Formalism_L2_SG_Pf_WFL_Qm_mulVec_bvec
import Theorems.hex_fc.hex_2b.Thm_Formalism_L2_SG_Pf_WFL_mat_apply_bvec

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
theorem _root_.solution (i j : Fin (2 * r + k + 1)) (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    (Qi ε e f wf z0 * g * Qm e f wf z0) i j = (Qi ε e f wf z0 *ᵥ (g *ᵥ colQ e f wf z0 j)) i := by
  rw [mat_apply_bvec (Qi ε e f wf z0 * g * Qm e f wf z0) i j, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Qm_mulVec_bvec]
end Formalism.L2.SG.Pf.WFL
