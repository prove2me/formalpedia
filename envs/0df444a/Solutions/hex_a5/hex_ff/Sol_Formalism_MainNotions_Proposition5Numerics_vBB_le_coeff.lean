-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.vBB_le_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:48:05.366961+00:00
-- url     : https://prove2.me/submissions/2df974b3-d21b-4e8e-bfc1-44c0ffb1b840

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
import Definitions.hex_26.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickLem
import Theorems.hex_80.hex_e1.Thm_Formalism_G0_WalkSharpP_le_top
import Theorems.hex_e6.hex_9d.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_zero_alt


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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ : Type}
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (F : MvPolynomial σ (KK O)) (m : σ →₀ ℕ) :
    vBB (O := O) p F ≤ vK p (F.coeff m) + (((padicValNat p (expFact m) : ℚ) / 2 : ℚ) : WithTop ℚ) := by
  by_cases h : m ∈ F.support
  · exact Finset.inf_le h
  · rw [notMem_support_iff.1 h, valuation_zero_alt, WithTop.top_add]
    exact le_top
end Formalism.MainNotions.Proposition5Numerics
