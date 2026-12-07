-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.gpt_ptOf_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:54:45.227964+00:00
-- url     : https://prove2.me/submissions/5dd0206d-a7e4-4be0-b5b6-acb10557607f

import Mathlib
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Theorems.hex_d6.hex_12.Thm_GlobalTheory_IntTerm_gpt_eq
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_44.hex_e5.Thm_GlobalTheory_IntTerm_RecTerm_GF_eq_zero_iff
import Theorems.hex_01.hex_76.Thm_GlobalTheory_IntTerm_RecTerm_Gq_ptOf_ne_zero_iff
import Theorems.hex_3a.hex_b6.Thm_GlobalTheory_IntTerm_Term_Gq_ptOf_ne_zero_iff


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
theorem _root_.solution : Formalism.MainNotions.S.LocalSplitGroups.Gpt (D.mem u).A.T (D.mem u').A.T t.ptOf ≠ 0 ↔
    t.GF D.host.F ≠ 0 ∧ t.At t.ptOf := by
  rw [gpt_eq, t.Gq_ptOf_ne_zero_iff, Ne, Ne, t.GF_eq_zero_iff]
end GlobalTheory.IntTerm.RecTerm
