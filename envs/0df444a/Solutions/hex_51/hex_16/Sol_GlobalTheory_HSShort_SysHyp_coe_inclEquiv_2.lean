-- Prove2me | solution 2 for GlobalTheory.HSShort.SysHyp.coe_inclEquiv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:29:49.91047+00:00
-- url     : https://prove2.me/submissions/2cdac4cf-0f93-4c6c-af50-8c6a8d950ade

import Mathlib
import Definitions.hex_c7.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InclEquiv
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_24.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifyStatement
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelLatticeSystemHyp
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
theorem solution (j : ℕ) (x : X.V j) :
    (inclEquiv X j x : Tot X.toGeo) = Pi.single j (x : X.Sec j) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
