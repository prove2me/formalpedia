-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.ddiv_eq_divDer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:38:05.177164+00:00
-- url     : https://prove2.me/submissions/9350ca63-8a9f-464a-ad2b-97c669c40997

import Definitions.hex_87.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_LiftBoundOfHypotheses
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {K : Type} [Field K]
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution {σ : Type} (M : σ →₀ ℕ) (F : MvPolynomial σ K) : ddiv M F = Formalism.MainNotions.G.divDer M F := by
  unfold ddiv Formalism.MainNotions.G.divDer
  refine Finset.sum_congr rfl fun α _ => ?_
  split_ifs with h
  · have e : ((M.prod fun k j => (α k).choose j : ℕ) : K) = α.prod fun x k => ((k.choose (M x) : ℕ) : K) := by
      rw [Finsupp.prod_of_support_subset M (Finsupp.support_mono h) (fun k j => (α k).choose j)
        (fun k _ => Nat.choose_zero_right _), Nat.cast_prod]
      rfl
    rw [e]
  · rfl
end Formalism.MainNotions.PlaneGram
