-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.isInCell_ptOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:21:23.091628+00:00
-- url     : https://prove2.me/submissions/fe2d60b2-17cf-4527-920b-5b2370d33662

import Mathlib
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Theorems.hex_c1.hex_d0.Thm_GlobalTheory_IntTerm_RecTerm_at_iff_isInCell
import Theorems.hex_44.hex_e5.Thm_GlobalTheory_IntTerm_RecTerm_GF_eq_zero_iff
import Theorems.hex_45.hex_27.Thm_GlobalTheory_PtEx_at_ptOf_of_relevant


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
theorem _root_.solution (hG : t.GF D.host.F ≠ 0) (hR : t.relevant) :
    IsInCell (ZhatOM (Formalism.MainNotions.S.Lat.ZhatL t.fl t.fl')) t.ptOf :=
  (t.at_iff_isInCell _).1 (GlobalTheory.PtEx.at_ptOf_of_relevant t hR fun h => hG (t.GF_eq_zero_iff.2 h))
end GlobalTheory.IntTerm.RecTerm
