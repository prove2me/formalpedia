-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.szT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:18:58.424115+00:00
-- url     : https://prove2.me/submissions/9fba1cff-1c96-45b2-a855-231b03c93afb

import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Definitions.hex_6e.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_Bridge
import Definitions.hex_c1.hex_5a.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_YVMapRowAct
import Definitions.hex_62.hex_23.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_TgtBidet
import Definitions.hex_f1.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_GeXZero
import Definitions.hex_69.hex_da.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_SzTLe
import Theorems.hex_c7.hex_89.Thm_Formalism_L2_PairingIndexBounds_Ent_colH_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (j : ℕ) (b : BX X) (k : Fin (cX X j b)) : szT X j b k ≤ NJ X (j + 1) := by
  unfold szT
  split_ifs
  · exact Nat.sub_le _ _
  · exact colH_le _ _
end Formalism.L2.PairingIndexBounds.Ent
