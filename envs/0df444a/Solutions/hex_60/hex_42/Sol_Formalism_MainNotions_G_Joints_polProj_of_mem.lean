-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.polProj_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:48:32.282378+00:00
-- url     : https://prove2.me/submissions/c9046bff-af63-4745-ab08-19048ad7b6ff

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_cc.hex_d0.Thm_Formalism_MainNotions_G_Joints_polProj_monomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (d : ι → ℕ) (F : MvPolynomial (ι × Fin r) K) (hF : F ∈ Pol K r d) : polProj K d F = F := by
  unfold Pol at hF
  rw [mem_restrictSupport_iff] at hF
  calc polProj K d F = polProj K d (∑ m ∈ F.support, monomial m (F.coeff m)) := by
        rw [support_sum_monomial_coeff]
    _ = ∑ m ∈ F.support, monomial m (F.coeff m) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [polProj_monomial, if_pos (show ∀ i, multideg m i = d i from hF hm)]
    _ = F := support_sum_monomial_coeff F
end Formalism.MainNotions.G.Joints
