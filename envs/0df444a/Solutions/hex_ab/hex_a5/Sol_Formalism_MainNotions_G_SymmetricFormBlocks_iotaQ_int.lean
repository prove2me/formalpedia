-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.iotaQ_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:34:51.09326+00:00
-- url     : https://prove2.me/submissions/bb453442-4da7-4dad-9a83-0fa4cfb51907

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_6b.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_PadicIntegersEmbeddingMapPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open Formalism.MainNotions.G
variable (p : ℕ) [hp : Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (hpm : (p : O) ∈ IsLocalRing.maximalIdeal O) (hp0 : (p : O) ≠ 0)
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] (x : ℤ_[p]) :
    iotaQ p O hpm hp0 (x : ℚ_[p]) = algebraMap O (KK O) (iota0 p O hpm x) := by
  unfold iotaQ
  exact IsFractionRing.lift_algebraMap _ x
end Formalism.MainNotions.G.SymmetricFormBlocks
