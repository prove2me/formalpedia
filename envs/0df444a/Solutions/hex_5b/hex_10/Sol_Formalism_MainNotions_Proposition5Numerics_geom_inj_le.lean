-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.geom_inj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:41:23.38014+00:00
-- url     : https://prove2.me/submissions/c7bc933a-b424-414d-9dc2-14e9d0da0c5e

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution {ι : Type} [Fintype ι] (t : ι → ℕ) (ht : Function.Injective t) (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    ∑ i, q ^ t i ≤ (1 - q)⁻¹ := by
  classical
  have hs : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one h0 h1
  rw [← Finset.sum_image (f := fun k : ℕ => q ^ k) (s := Finset.univ) (g := t)
    (fun i _ j _ h => ht h)]
  rw [← tsum_geometric_of_lt_one h0 h1]
  first
    | exact hs.sum_le_tsum _ (fun i _ => pow_nonneg h0 i)
    | exact sum_le_tsum _ (fun i _ => pow_nonneg h0 i) hs
end Formalism.MainNotions.Proposition5Numerics
