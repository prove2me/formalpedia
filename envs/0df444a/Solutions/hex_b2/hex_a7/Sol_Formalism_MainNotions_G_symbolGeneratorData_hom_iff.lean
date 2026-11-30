-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.hom_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:28:14.068057+00:00
-- url     : https://prove2.me/submissions/d008072b-c283-4e71-afa5-c53172cf2fea

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Theorems.hex_38.hex_e0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weight_eq_normal_degree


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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution {R : Type*} [CommRing R] (P : MvPolynomial (TV n' k) R) (o : ℕ) :
    (∀ m ∈ P.support, normDeg r m = o) ↔ IsWeightedHomogeneous (normalVariableWeight n' k r) P o := by
  constructor
  · intro h m hm; rw [weight_eq_normal_degree]; exact h m (mem_support_iff.2 hm)
  · intro h m hm; rw [← weight_eq_normal_degree]; exact h (mem_support_iff.1 hm)
end Formalism.MainNotions.G.symbolGeneratorData
