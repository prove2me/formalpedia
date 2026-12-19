-- Prove2me | solution 1 for GlobalTheory.UPoinc.uMinSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T18:45:06.697007+00:00
-- url     : https://prove2.me/submissions/cdc3dc25-3939-4fd3-a365-e13880bd8cda

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_c2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralCompactificationExistsViaThetaStatement
import Definitions.hex_e7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIntegralCompactificationsExist
import Theorems.hex_ba.hex_c6.Thm_GlobalTheory_T_unitary_integral_compactification_exists_via_theta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
open GlobalTheory GlobalTheory.UPoinc
namespace GlobalTheory.UPoinc
theorem _root_.solution : UMinSt := GlobalTheory.T.unitary_integral_compactification_exists_via_theta
end GlobalTheory.UPoinc
