-- Prove2me | solution 1 for GlobalTheory.HSShort.SysHyp.coe_eq_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:01:27.400564+00:00
-- url     : https://prove2.me/submissions/3b5168e6-8cbc-40c5-9662-435ecbefc675

import Mathlib
import Definitions.hex_c7.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InclEquiv
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_24.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifyStatement
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelLatticeSystemHyp
import Theorems.hex_51.hex_16.Thm_GlobalTheory_HSShort_SysHyp_coe_inclEquiv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.SysHyp
variable {F : Type} [Field F] [NumberField F]
variable (X : Data F)
namespace GlobalTheory.HSShort.SysHyp
theorem _root_.solution (j : ℕ) (x : LinearMap.range (incl X j)) :
    (x : Tot X.toGeo) = Pi.single j ((inclEquiv X j).symm x : X.Sec j) := by
  rw [← coe_inclEquiv, LinearEquiv.apply_symm_apply]
end GlobalTheory.HSShort.SysHyp
