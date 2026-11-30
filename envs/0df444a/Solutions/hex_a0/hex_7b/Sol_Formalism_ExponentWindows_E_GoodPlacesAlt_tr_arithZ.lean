-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.tr_arithZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:43.185186+00:00
-- url     : https://prove2.me/submissions/f38ef283-4b02-460c-a65b-3f93d6b71b19

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (lam D y M r a sg : ℤ) (hl : 2 ≤ lam) (hD : 1 ≤ D)
    (hs : (y * D + M) * (lam + 1) ≤ sg * (D * lam ^ 2)) (ha : lam * a ≤ (lam + 1) * r)
    (hsa : sg + 1 ≤ a) : M ≤ D * (lam * r - y - a + sg) := by
  have hlD : 0 ≤ lam * D := by positivity
  have h1 : lam * D * (lam * a) ≤ lam * D * ((lam + 1) * r) := mul_le_mul_of_nonneg_left ha hlD
  have h1' : D * lam ^ 2 * (sg + 1) ≤ D * lam ^ 2 * a :=
    mul_le_mul_of_nonneg_left hsa (by positivity)
  have h2 : M ≤ D * (lam * r - y) := by
    have h3 : (lam + 1) * (y * D + M) ≤ (lam + 1) * (lam * D * r) := by nlinarith
    have := le_of_mul_le_mul_left h3 (by linarith)
    linarith
  have hc : 0 ≤ lam ^ 2 - lam - 1 := by nlinarith
  have h4 : (lam ^ 2 - lam - 1) * M ≤ (lam ^ 2 - lam - 1) * (D * (lam * r - y)) :=
    mul_le_mul_of_nonneg_left h2 hc
  have h5 : lam ^ 2 * M ≤ lam ^ 2 * (D * (lam * r - y - a + sg)) := by nlinarith
  exact le_of_mul_le_mul_left h5 (by positivity)
end Formalism.ExponentWindows.E.GoodPlacesAlt
