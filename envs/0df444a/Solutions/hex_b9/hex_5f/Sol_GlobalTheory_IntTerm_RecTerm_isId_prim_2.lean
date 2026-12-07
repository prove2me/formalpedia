-- Prove2me | solution 2 for GlobalTheory.IntTerm.RecTerm.isId_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:43:35.249302+00:00
-- url     : https://prove2.me/submissions/3f6cbd44-5e60-463a-841f-bfa87ca04be8

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_3a.hex_b6.Thm_GlobalTheory_IntTerm_Term_Gq_ptOf_ne_zero_iff
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
import Theorems.hex_44.hex_e5.Thm_GlobalTheory_IntTerm_RecTerm_GF_eq_zero_iff
import Theorems.hex_92.hex_f9.Thm_GlobalTheory_IntTerm_RecTerm_isId_props
import Theorems.hex_01.hex_76.Thm_GlobalTheory_IntTerm_RecTerm_Gq_ptOf_ne_zero_iff
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word}
namespace GlobalTheory.IntTerm
namespace RecTerm
theorem _root_.solution (t : RecTerm D u u') (h : t.isId) : t.prim ∧
    Gq (starRingEnd D.host.E) ((D.mem u).A.T : D.host.E) ((D.mem u').A.T : D.host.E)
      (Formalism.MainNotions.S.ptMat t.ptOf) = 0 :=
  ⟨(t.isId_props.2.1.2 (t.isId_props.1.1 h)).prim (isFrame_recFrame D u), by_contra fun k =>
    (t.Gq_ptOf_ne_zero_iff.1 k).1 (t.GF_eq_zero_iff.1 (t.isId_props.2.2 h).2)⟩
end RecTerm
end GlobalTheory.IntTerm
