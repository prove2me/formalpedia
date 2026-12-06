-- Prove2me | solution 2 for GlobalTheory.IntTerm.RecTerm.GF_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:30:43.311728+00:00
-- url     : https://prove2.me/submissions/e1d3162a-95c2-4de4-a5a4-26faee04b781

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_90.hex_b1.Thm_GlobalTheory_IntTerm_Term_algebraMap_GF
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
import Theorems.hex_71.hex_51.Thm_GlobalTheory_IntTerm_RecTerm_algebraMap_GF
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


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
theorem _root_.solution (t : RecTerm D u u') : t.GF D.host.F = 0 ↔ t.G = 0 := by
  rw [← Term.algebraMap_GF t D.host.F star_star (fun x => (D.sp.cm.fixed x).1) (isFrame_recFrame D u)
    (map_natCast _ _) (map_natCast _ _), map_eq_zero]
end RecTerm
end GlobalTheory.IntTerm
