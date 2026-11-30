-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.CData.Ds_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:05:19.765301+00:00
-- url     : https://prove2.me/submissions/b61ede3c-dcd9-4029-96aa-1125117cc004

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_0c.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_CData_fdegAll_nonneg
import Theorems.hex_2b.hex_39.Thm_Formalism_MainNotions_BridgeLemma_CData_e_one_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)
namespace Formalism.MainNotions.BridgeLemma.CData
theorem _root_.solution (hp : X.I.IsPosType X.e) : 0 ≤ X.Ds := by
  unfold Ds AutInst.Dstar AutInst.vol
  exact mul_nonneg (mul_nonneg X.fdegAll_nonneg ENNReal.toReal_nonneg) (X.e_one_nonneg hp)
end Formalism.MainNotions.BridgeLemma.CData
