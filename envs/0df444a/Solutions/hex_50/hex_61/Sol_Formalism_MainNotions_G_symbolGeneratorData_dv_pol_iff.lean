-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_pol_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:00:35.203054+00:00
-- url     : https://prove2.me/submissions/c7361e29-9ed0-4524-916d-6c846d4fa4b6

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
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
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (F : MvPolynomial (ι × Fin n) R) (d : ι → ℕ) :
    F ∈ Pol R n d ↔ IsWeightedHomogeneous (letterWeight (ι := ι) (n := n)) F d := by
  unfold Pol
  rw [mem_restrictSupport_iff]
  constructor
  · intro h m hm
    have h' : ∀ i, multideg m i = d i := h (Finset.mem_coe.2 (mem_support_iff.2 hm))
    rw [weight_eq_multidegree_fun]; funext i; exact h' i
  · intro h m hm
    show ∀ i, multideg m i = d i
    intro i
    have := h (mem_support_iff.1 (Finset.mem_coe.1 hm))
    rw [weight_eq_multidegree_fun] at this
    exact congrFun this i
end Formalism.MainNotions.G.symbolGeneratorData
