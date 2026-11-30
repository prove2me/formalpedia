-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.md_pol_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:46:12.821124+00:00
-- url     : https://prove2.me/submissions/5496e8ea-b6e7-4699-9381-b901d2493e2b

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_4c.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_MdWeightMapDomain
import Theorems.hex_63.hex_77.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weight_eq_multidegree_fun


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
variable {R : Type} [CommRing R] {ι ι' : Type} {n : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution [Fintype ι] (P : MvPolynomial (ι × Fin n) R) (d : ι → ℕ) :
    P ∈ Pol R n d ↔ IsWeightedHomogeneous letterWeight P d := by
  unfold Pol
  rw [mem_restrictSupport_iff]
  constructor
  · intro h m hm
    rw [weight_eq_multidegree_fun]
    funext i
    exact h (Finset.mem_coe.2 (mem_support_iff.2 hm)) i
  · intro h m hm i
    have := h (mem_support_iff.1 (Finset.mem_coe.1 hm))
    rw [weight_eq_multidegree_fun] at this
    exact congrFun this i
end Formalism.MainNotions.G.symbolGeneratorData
