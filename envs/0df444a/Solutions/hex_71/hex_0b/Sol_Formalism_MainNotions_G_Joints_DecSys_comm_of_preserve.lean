-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.DecSys.comm_of_preserve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:27:53.611493+00:00
-- url     : https://prove2.me/submissions/ed8422d7-61a9-4f63-9406-55529b3a569b

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {W : I → Submodule K V} {e : I → Module.End K V}
namespace Formalism.MainNotions.G.Joints
namespace DecSys
theorem _root_.solution (h : DecSys W e) (A : Module.End K V) (hA : ∀ mu, ∀ x ∈ W mu, A x ∈ W mu)
    (mu : I) (x : V) : A (e mu x) = e mu (A x) := by
  obtain ⟨T, h1⟩ := h.cover x
  have h2 : e mu (A x) = ∑ nu ∈ T, e mu (A (e nu x)) := by
    conv_lhs => rw [h1]
    rw [map_sum, map_sum]
  rw [h2]
  by_cases hmu : mu ∈ T
  · rw [Finset.sum_eq_single_of_mem mu hmu fun nu _ hne => h.zero_on mu nu hne _ (hA nu _ (h.mem nu x))]
    exact (h.id_on mu _ (hA mu _ (h.mem mu x))).symm
  · rw [h.zero_of_not_mem h1 hmu, map_zero]
    refine (Finset.sum_eq_zero fun nu hnu => ?_).symm
    exact h.zero_on mu nu (fun hh : nu = mu => hmu (hh ▸ hnu)) _ (hA nu _ (h.mem nu x))
end DecSys
end Formalism.MainNotions.G.Joints
