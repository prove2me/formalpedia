-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.segment_substitution_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:10.347149+00:00
-- url     : https://prove2.me/submissions/d9d55bff-e282-46e0-9893-6e3ec581ed89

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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ) (p : ℕ)
variable (K : ℕ)
variable (O : Type) [CommRing O]
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (Y : MvPolynomial (Fin (Mj F j) × Fin (r + K)) O) :
    phSeg O K p F j (plnm F j O K Y) =
      aeval (fun v => (X (rho F j (r + K) v) : RRing O n' (r + K)) ^ omL F j p v.1) Y := by
  unfold phSeg plnm
  rw [aeval_rename]
  rfl
end Formalism.MainNotions.G.symbolGeneratorData
