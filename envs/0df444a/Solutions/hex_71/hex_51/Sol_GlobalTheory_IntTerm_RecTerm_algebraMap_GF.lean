-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.algebraMap_GF
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:28:46.676848+00:00
-- url     : https://prove2.me/submissions/d5d230ff-76f8-48d4-9901-e567ef3f0edf

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_c0.hex_51.Thm_GlobalTheory_IntTerm_Term_G_eq_minor
import Theorems.hex_90.hex_b1.Thm_GlobalTheory_IntTerm_Term_algebraMap_GF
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
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word}
theorem solution (t : RecTerm D u u') :
    algebraMap D.host.F D.host.E (t.GF D.host.F) =
      t.minor (D.R.rS + 1) le_rfl * star (t.minor (D.R.rS + 1) le_rfl) -
        ((D.mem u).A.T : D.host.E) * ((D.mem u').A.T : D.host.E) *
          (t.minor D.R.rS (Nat.le_succ _) * star (t.minor D.R.rS (Nat.le_succ _))) := by
  exact (Term.algebraMap_GF t D.host.F star_star (fun x => (D.sp.cm.fixed x).1) (isFrame_recFrame D u) (map_natCast _ _)
    (map_natCast _ _)).trans (t.G_eq_minor (isFrame_recFrame D u))
