-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.GF_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:11:32.392916+00:00
-- url     : https://prove2.me/submissions/490f9283-e13e-44c3-bba5-308a8d93107b

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_90.hex_b1.Thm_GlobalTheory_IntTerm_Term_algebraMap_GF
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
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word}
theorem solution (t : RecTerm D u u') : t.GF D.host.F = 0 ↔ t.G = 0 := by
  rw [← Term.algebraMap_GF t D.host.F star_star (fun x => (D.sp.cm.fixed x).1) (isFrame_recFrame D u)
    (map_natCast _ _) (map_natCast _ _), map_eq_zero]
