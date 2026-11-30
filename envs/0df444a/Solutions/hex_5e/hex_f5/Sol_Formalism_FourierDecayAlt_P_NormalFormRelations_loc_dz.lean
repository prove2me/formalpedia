-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.loc_dz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:16.189943+00:00
-- url     : https://prove2.me/submissions/4036ce98-4be8-497f-9a2c-ed4a32db383e

import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Definitions.hex_5d.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_ModelLoc
import Theorems.hex_fa.hex_de.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_euler_loc
import Theorems.hex_d9.hex_d2.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_act_sc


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
theorem _root_.solution (g : MA.SmQ P.r P.TT) (v : M.Var P.r) (Z : (MA.DQ P).Op) :
    MA.sc P (MA.DQ P) ((MA.DQ P).mkP ((MA.DQ P).mulOp g * (MA.DQ P).ev v) Z) ∈ locAlg P := fun U hU f hf ρ q hq => by
  rw [act_sc]
  show MA.evQ P g q * MA.evQ P (MA.eulerQ v (f ρ)) q = 0
  rw [euler_loc v hU (f ρ) (hf ρ) q hq, mul_zero]
end Formalism.FourierDecayAlt.P.NormalFormRelations
