-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.valuation_one_eq_zero_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:41:34.907664+00:00
-- url     : https://prove2.me/submissions/e605f5d1-5eba-40ef-a037-3116e968f346

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Theorems.hex_c1.hex_4a.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_algebraMap_eq_alt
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
theorem _root_.solution : vK p (1 : KK O) = 0 := by
  have h := valuation_mul_alt p (1 : KK O) 1
  rw [mul_one] at h
  have hne : vK p (1 : KK O) ≠ ⊤ := by
    have h1 := valuation_algebraMap_eq_alt (O := O) p 1 one_ne_zero
    rw [map_one] at h1
    rw [h1]; exact WithTop.coe_ne_top
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← hq, ← WithTop.coe_add, WithTop.coe_inj] at h
  rw [← hq]
  have : q = 0 := by linarith
  rw [this]; rfl
end Formalism.MainNotions.Proposition5Numerics
