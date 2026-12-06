-- Prove2me | solution 2 for GlobalTheory.IntTerm.RecTerm.isId_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:29:21.48128+00:00
-- url     : https://prove2.me/submissions/5d9a1014-6a3b-4a17-8a73-1e10e58dbc57

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_9a.hex_79.Thm_GlobalTheory_IntTerm_Term_isId_iff_FeqF
import Theorems.hex_cc.hex_df.Thm_GlobalTheory_IntTerm_Term_inS_iff_FeqF
import Theorems.hex_c5.hex_e6.Thm_GlobalTheory_IntTerm_Term_inS_props
import Theorems.hex_b1.hex_c2.Thm_GlobalTheory_IntTerm_isHermU_gram
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
import Theorems.hex_44.hex_e5.Thm_GlobalTheory_IntTerm_RecTerm_GF_eq_zero_iff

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
theorem _root_.solution (t : RecTerm D u u') :
    (t.isId ↔ t.FeqF) ∧ (t.inS ↔ t.FeqF) ∧ (t.isId → t.relevant ∧ t.GF D.host.F = 0) := by
  have hJ := (isHermU_gram (D.sp.Y 0)).2
  have h1 := t.isId_iff_FeqF hJ (isFrame_recFrame D u)
  have h2 := t.inS_iff_FeqF hJ (isFrame_recFrame D u)
  refine ⟨h1, h2, fun h => ?_⟩
  have := (h2.2 (h1.1 h)).props (isFrame_recFrame D u) (map_natCast _ _)
  exact ⟨this.2.1, t.GF_eq_zero_iff.2 this.2.2.1⟩
end RecTerm
end GlobalTheory.IntTerm
