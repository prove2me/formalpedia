-- Prove2me | solution 1 for GlobalTheory.T.integralFramedPoint_model_polarised_generic_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:52:20.394674+00:00
-- url     : https://prove2.me/submissions/d96ddb7d-902f-41b9-9dd1-2383ad5d2777

import Mathlib
import Definitions.hex_c4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralFramedPointModelPolarisedGenericFibre
import Definitions.hex_ca.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CubWeilOfInjective
import Definitions.hex_75.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralFramedPointModelPolarisedGenericFibreStatement
import Theorems.hex_ad.hex_24.Thm_GlobalTheory_AlphaPair_polAt_of_intData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev pt addOf)
open ReciprocityTheory.PGsh.Be2 (nEval)
open GlobalTheory.UU (CubWeil)
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.FormalSeriesBounds IsLocalRing GlobalTheory.AlphaPair
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (T : CDVR) (io : c.F →+* T.Fr) (y : letI := io.toAlgebra; FrPt Xo c T.Fr) (I : IntData Xo c T io y), GlobalTheory.LN.PolAt I.G (Out.jK T.V) := by
  first | exact @GlobalTheory.AlphaPair.polAt_of_intData | exact GlobalTheory.AlphaPair.polAt_of_intData | (intros; apply GlobalTheory.AlphaPair.polAt_of_intData <;> assumption)
end _root_.GlobalTheory.T
