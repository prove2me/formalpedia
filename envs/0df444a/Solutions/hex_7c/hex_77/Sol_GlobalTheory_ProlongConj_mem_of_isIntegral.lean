-- Prove2me | solution 1 for GlobalTheory.ProlongConj.mem_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:28:59.098046+00:00
-- url     : https://prove2.me/submissions/f6faed9e-223e-4a8c-aafd-8bc039da0961

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemValuationSubringOfIsIntegral
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraBis
import Definitions.hex_3c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransitiveOnValuationRings
import Theorems.hex_05.hex_e6.Thm_GlobalTheory_IntegralInValuationSubring_mem_valuationSubring_of_isIntegral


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
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.ProlongConj
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.ProlongConj
theorem _root_.solution {R : Type} [CommRing R] [Algebra R Ω] (A : ValuationSubring Ω)
    (hR : ∀ r : R, algebraMap R Ω r ∈ A) {b : Ω} (hb : IsIntegral R b) : b ∈ A := by
  first
  | (rename_i h_1 h_3 h_4; revert Ω h_1 R h_3 h_4 A hR b hb; exact @_root_.GlobalTheory.IntegralInValuationSubring.mem_valuationSubring_of_isIntegral)
  | exact @_root_.GlobalTheory.IntegralInValuationSubring.mem_valuationSubring_of_isIntegral
  | exact _root_.GlobalTheory.IntegralInValuationSubring.mem_valuationSubring_of_isIntegral
  | (apply _root_.GlobalTheory.IntegralInValuationSubring.mem_valuationSubring_of_isIntegral <;> assumption)
  | (intros; apply _root_.GlobalTheory.IntegralInValuationSubring.mem_valuationSubring_of_isIntegral <;> assumption)
  | (intros; apply @_root_.GlobalTheory.IntegralInValuationSubring.mem_valuationSubring_of_isIntegral <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.IntegralInValuationSubring.mem_valuationSubring_of_isIntegral ..)
end GlobalTheory.ProlongConj
