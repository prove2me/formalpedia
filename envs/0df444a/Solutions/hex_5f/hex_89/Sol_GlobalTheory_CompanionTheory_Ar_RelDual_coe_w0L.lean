-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RelDual.coe_w0L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:41:16.365635+00:00
-- url     : https://prove2.me/submissions/49b57b66-c8f5-4683-9ced-8e04a3b7e4ee

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_7d.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealPadicGeneratorLogNormStatement
import Definitions.hex_c5.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsCoordinate
import Definitions.hex_e1.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualBasisTraceLogNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RelDual
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.Ar.RelDual
theorem _root_.solution (H : Host E) : ((w0L H : Kf H) : E) = H.w0 := rfl
end GlobalTheory.CompanionTheory.Ar.RelDual
