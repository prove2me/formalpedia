-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.zhatL_fl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:25:54.935486+00:00
-- url     : https://prove2.me/submissions/a84bab46-79c3-46c6-8cf6-95e72b652951

import Mathlib
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Theorems.hex_f9.hex_17.Thm_GlobalTheory_IntTerm_zhatL_eq
import Theorems.hex_80.hex_84.Thm_GlobalTheory_IntTerm_RecTerm_coMat_fl
import Theorems.hex_9f.hex_f6.Thm_P2M_GlobalTheory_IntTerm_RecTerm_coMat_fl__d24fc474cd62

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair Formalism.BasicNotions
open Formalism.MainNotions.S (FlagG ZhatOM IsInCell ptMat)
open Formalism.MainNotions.S.Lat (LFlag hS Tu gS)
open GlobalTheory GlobalTheory.IntTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word}
open GlobalTheory.IntTerm.RecTerm
variable (t : RecTerm D u u')
namespace GlobalTheory.IntTerm.RecTerm
theorem _root_.solution : Formalism.MainNotions.S.Lat.ZhatL t.fl t.fl' = t.Zhat := by
  rw [zhatL_eq, coMat_fl, coMat_fl']; rfl
end GlobalTheory.IntTerm.RecTerm
