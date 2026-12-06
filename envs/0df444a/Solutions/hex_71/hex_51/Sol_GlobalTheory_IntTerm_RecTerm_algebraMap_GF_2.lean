-- Prove2me | solution 2 for GlobalTheory.IntTerm.RecTerm.algebraMap_GF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:24:50.921323+00:00
-- url     : https://prove2.me/submissions/17ecc349-2347-4e6e-8bb0-cfc2d2ba7dea

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_c0.hex_51.Thm_GlobalTheory_IntTerm_Term_G_eq_minor
import Theorems.hex_90.hex_b1.Thm_GlobalTheory_IntTerm_Term_algebraMap_GF
import Theorems.hex_e2.hex_f7.Thm_GlobalTheory_IntTerm_isFrame_recFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_IntTerm_Transp_trans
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
theorem _root_.solution (t : RecTerm D u u') :
    algebraMap D.host.F D.host.E (t.GF D.host.F) =
      t.minor (D.R.rS + 1) le_rfl * star (t.minor (D.R.rS + 1) le_rfl) -
        ((D.mem u).A.T : D.host.E) * ((D.mem u').A.T : D.host.E) *
          (t.minor D.R.rS (Nat.le_succ _) * star (t.minor D.R.rS (Nat.le_succ _))) :=
  (Term.algebraMap_GF t D.host.F star_star (fun x => (D.sp.cm.fixed x).1) (isFrame_recFrame D u) (map_natCast _ _)
    (map_natCast _ _)).trans (t.G_eq_minor (isFrame_recFrame D u))
end RecTerm
end GlobalTheory.IntTerm
