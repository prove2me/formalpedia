-- Prove2me | solution 1 for P2M_GlobalTheory_T_isAbelianScheme_of_smConn_of_isProper__a878db9b4511
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:47:09.535229+00:00
-- url     : https://prove2.me/submissions/a1e72835-65f1-4c84-aa86-35d69624bf38

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfSmConnOfIsProper
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_6c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfSmConnOfIsProperStatement
import Theorems.hex_46.hex_99.Thm_GlobalTheory_SmConnProper_isAbelianScheme_of_smConn_of_isProper
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G], GlobalTheory.SS.SmConn G → IsProper G.hom → IsAbelianScheme G := by
  first | exact @GlobalTheory.SmConnProper.isAbelianScheme_of_smConn_of_isProper | exact GlobalTheory.SmConnProper.isAbelianScheme_of_smConn_of_isProper | (intros; apply GlobalTheory.SmConnProper.isAbelianScheme_of_smConn_of_isProper <;> assumption)
end _root_.GlobalTheory.T
