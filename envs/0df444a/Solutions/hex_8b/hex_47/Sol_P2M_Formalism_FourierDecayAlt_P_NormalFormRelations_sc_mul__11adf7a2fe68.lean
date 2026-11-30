-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_NormalFormRelations_sc_mul__11adf7a2fe68
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:59:15.873155+00:00
-- url     : https://prove2.me/submissions/ea9b68d3-022c-45e5-839e-8ee8fbcbf5fd

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
noncomputable section
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (x y : (MA.DQ P).Pr) : MA.sc P (MA.DQ P) (x * y) = MA.sc P (MA.DQ P) x * MA.sc P (MA.DQ P) y := by
  simp only [MA.sc, map_mul]
end Formalism.FourierDecayAlt.P.NormalFormRelations
