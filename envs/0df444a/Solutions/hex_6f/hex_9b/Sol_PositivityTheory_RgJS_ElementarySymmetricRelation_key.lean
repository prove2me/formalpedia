-- Prove2me | solution 1 for PositivityTheory.RgJS.ElementarySymmetricRelation.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:47:06.180876+00:00
-- url     : https://prove2.me/submissions/e034eb20-ce4b-4f6a-87d1-e2ba0da25461

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
import Theorems.hex_10.hex_cf.Thm_PositivityTheory_RgJS_ElementarySymmetricRelation_geom_mul
import Theorems.hex_a8.hex_3e.Thm_PositivityTheory_RgJS_ElementarySymmetricRelation_coeff_prod_geom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.ElementarySymmetricRelation
variable {m : ℕ}
namespace PositivityTheory.RgJS.ElementarySymmetricRelation
theorem _root_.solution (α : Fin m → ℂ) :
    (PowerSeries.mk fun p => hN p α : PowerSeries ℂ) * ∏ i, (1 - C (α i) * X) = 1 := by
  have h1 : (PowerSeries.mk fun p => hN p α : PowerSeries ℂ) = ∏ i, (PowerSeries.mk fun n => α i ^ n : PowerSeries ℂ) := by
    ext p
    rw [coeff_mk, coeff_prod_geom]
  rw [h1, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => geom_mul (α i)
end PositivityTheory.RgJS.ElementarySymmetricRelation
