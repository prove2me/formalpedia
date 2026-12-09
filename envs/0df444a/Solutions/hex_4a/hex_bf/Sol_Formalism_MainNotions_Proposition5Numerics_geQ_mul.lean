-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.geQ_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:41:32.585254+00:00
-- url     : https://prove2.me/submissions/9c4ccd14-06c0-4dfa-b1ae-572208c600bc

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Theorems.hex_2d.hex_8c.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_mul_alt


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
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (x y : KK O) {s t : ℝ} (hx : geQ (vK p x) s) (hy : geQ (vK p y) t) : geQ (vK p (x * y)) (s + t) := by
  intro q hq
  rw [valuation_mul_alt] at hq
  obtain ⟨a, b, ha, hb, hab⟩ := WithTop.add_eq_coe.1 hq
  have h1 := hx a ha.symm
  have h2 := hy b hb.symm
  rw [← hab]
  push_cast
  linarith
end Formalism.MainNotions.Proposition5Numerics
