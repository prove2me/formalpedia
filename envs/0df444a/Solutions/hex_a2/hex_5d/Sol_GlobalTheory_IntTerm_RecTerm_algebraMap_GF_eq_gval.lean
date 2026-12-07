-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.algebraMap_GF_eq_gval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:27:07.630206+00:00
-- url     : https://prove2.me/submissions/bf89ecaa-d00d-4d91-bdd2-766c61b0862f

import Mathlib
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Theorems.hex_eb.hex_ef.Thm_GlobalTheory_IntTerm_RecTerm_gval_fl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_04.Thm_GlobalTheory_IntPair_Moves_symm
import Theorems.hex_71.hex_51.Thm_GlobalTheory_IntTerm_RecTerm_algebraMap_GF
import Theorems.hex_c0.hex_51.Thm_GlobalTheory_IntTerm_Term_G_eq_minor
import Theorems.hex_90.hex_b1.Thm_GlobalTheory_IntTerm_Term_algebraMap_GF
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_IntTerm_Transp_symm
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
import Theorems.hex_61.hex_ab.Thm_GlobalTheory_SA_FlagExample_gval_fl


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
theorem _root_.solution :
    algebraMap D.host.F D.host.E (t.GF D.host.F) = Formalism.MainNotions.S.Lat.Gval t.fl t.fl' := by
  rw [gval_fl, t.algebraMap_GF]; exact (t.G_eq_minor (isFrame_recFrame D u)).symm
end GlobalTheory.IntTerm.RecTerm
