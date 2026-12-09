-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.CoefGe.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:37:51.470982+00:00
-- url     : https://prove2.me/submissions/dc3f9124-4187-48d7-95b6-117041c436cd

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Theorems.hex_71.hex_61.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_mono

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
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ τ : Type}
namespace Formalism.MainNotions.Proposition5Numerics
namespace CoefGe
theorem _root_.solution {F : MvPolynomial σ (KK O)} {s t : ℝ} (h : s ≤ t) (hF : CoefGe p F t) : CoefGe p F s :=
  fun mo => geQ_mono h (hF mo)
end CoefGe
end Formalism.MainNotions.Proposition5Numerics
