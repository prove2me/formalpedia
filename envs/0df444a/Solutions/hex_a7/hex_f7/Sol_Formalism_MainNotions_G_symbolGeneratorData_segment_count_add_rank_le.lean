-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.segment_count_add_rank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:07.472774+00:00
-- url     : https://prove2.me/submissions/0c5cc6b0-cf7d-4612-9a29-4be5864c8a4b

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (Cx : Ctx p n' r K O) (j : ℤ)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution : Mj Cx.Fr j + r ≤ K := by
  have h1 : (Cx.Fr.letters j).card ≤ Cx.N₁ := Cx.hV.2.2.2.2.2.2.2.1 j
  have h2 := Cx.hK
  show (Cx.Fr.letters j).card + r ≤ K
  omega
end Formalism.MainNotions.G.symbolGeneratorData
