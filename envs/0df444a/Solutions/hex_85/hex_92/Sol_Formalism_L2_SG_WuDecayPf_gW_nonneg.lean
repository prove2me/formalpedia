-- Prove2me | solution 1 for Formalism.L2.SG.WuDecayPf.gW_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:00:59.526312+00:00
-- url     : https://prove2.me/submissions/c8680330-8a94-4a4a-9938-f51b9611fdc8

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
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
theorem _root_.solution (v : InfinitePlace X.B.I.F) (g : Formalism.REAL.UJ (X.B.I.ε v)) : 0 ≤ gW X v g :=
  mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (opn_nonneg _) _)
end Formalism.L2.SG.WuDecayPf
