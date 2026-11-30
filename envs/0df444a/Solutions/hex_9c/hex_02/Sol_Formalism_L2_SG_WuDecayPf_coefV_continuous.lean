-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.coefV_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:13:24.644285+00:00
-- url     : https://prove2.me/submissions/4db2abec-08d0-4ae4-b0e9-76310270f2c1

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf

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
theorem _root_.solution (v : InfinitePlace X.B.I.F) : Continuous (coefV X v) := by
  have hc := (X.ds v).2.2.1.2.2 (X.B.w v)
  have hu : Continuous fun g : Formalism.REAL.UJ (X.B.I.ε v) => uMat g :=
    Units.continuous_val.comp continuous_subtype_val
  have h2 : Continuous fun g : Formalism.REAL.UJ (X.B.I.ε v) => X.B.σ v (uMat g) (X.B.w v) :=
    hc.comp_continuous hu fun g => g.2
  exact continuous_const.inner h2
end Formalism.L2.SG.WuDecayPf
