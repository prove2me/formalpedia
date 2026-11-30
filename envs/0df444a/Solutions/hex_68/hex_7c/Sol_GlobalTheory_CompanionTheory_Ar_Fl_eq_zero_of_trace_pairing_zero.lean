-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fl.eq_zero_of_trace_pairing_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:52:43.123922+00:00
-- url     : https://prove2.me/submissions/ad42fa71-6360-465b-9977-ae1d8c067f9f

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_47.hex_97.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SesqSesquilinearSkewHermitian
import Theorems.hex_1b.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_expand_dual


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.Fl
theorem _root_.solution {z : E} (h : ∀ c : 𝓞 E, Algebra.trace ℚ E ((c : E) * z) = 0) : z = 0 := by
  rw [HT.LatBasic.expand_dual z]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk := h (RingOfIntegers.basis E k)
  rw [integralBasis_apply, mul_comm, ← RingOfIntegers.coe_eq_algebraMap, hk, zero_smul]
end GlobalTheory.CompanionTheory.Ar.Fl
