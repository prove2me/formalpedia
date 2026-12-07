-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.gpt_of_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:23:39.867338+00:00
-- url     : https://prove2.me/submissions/061c3ab5-0b74-4c6f-95f7-e07793ac41dd

import Mathlib
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Theorems.hex_d6.hex_12.Thm_GlobalTheory_IntTerm_gpt_eq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_ad.hex_5d.Thm_GlobalTheory_IntTerm_LiesAt_Gq_eq
import Theorems.hex_2d.hex_4e.Thm_GlobalTheory_IntTerm_Term_At_Gq_eq
import Theorems.hex_3d.hex_bd.Thm_GlobalTheory_IntTerm_Transp_Gq_eq
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_IntTerm_Transp_trans
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame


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
theorem _root_.solution {w : Formalism.MainNotions.S.Point D.host.E (D.R.rS + 1)} (h : t.At w) :
    Formalism.MainNotions.S.LocalSplitGroups.Gpt (D.mem u).A.T (D.mem u').A.T w = t.G :=
  (gpt_eq _ _ w).trans (h.Gq_eq (isFrame_recFrame D u))
end GlobalTheory.IntTerm.RecTerm
