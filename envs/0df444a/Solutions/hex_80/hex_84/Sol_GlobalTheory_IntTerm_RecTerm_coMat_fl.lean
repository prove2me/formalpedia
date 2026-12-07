-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.coMat_fl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:40:26.964942+00:00
-- url     : https://prove2.me/submissions/58e7daa2-5ae7-4fcc-96e7-cdfb893ef5c3

import Mathlib
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Theorems.hex_1c.hex_98.Thm_GlobalTheory_IntTerm_coMat_lflagOf
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution : coMat (hS D) (Formalism.MainNotions.S.Lat.frame t.fl) = recFrame D u := by
  exact coMat_lflagOf (isFrame_recFrame D u)
