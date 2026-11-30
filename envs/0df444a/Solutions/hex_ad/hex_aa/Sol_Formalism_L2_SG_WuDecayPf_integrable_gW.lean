-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.integrable_gW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:28.866201+00:00
-- url     : https://prove2.me/submissions/ba0f9306-7e7c-4c3c-86db-9a0e236c301f

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Theorems.hex_85.hex_92.Thm_Formalism_L2_SG_WuDecayPf_gW_nonneg
import Theorems.hex_f0.hex_35.Thm_Formalism_L2_SG_WuDecayPf_continuous_gW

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
theorem _root_.solution (hC : CoefWeighted X) (v : InfinitePlace X.B.I.F) :
    Integrable (gW X v) (Formalism.REAL.muG (X.B.I.ε v)) := by
  refine ⟨(continuous_gW X v).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  refine lt_of_eq_of_lt (lintegral_congr fun g => ?_) (hC v)
  rw [← ofReal_norm, Real.norm_of_nonneg (gW_nonneg X v g), gW,
    ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
end Formalism.L2.SG.WuDecayPf
