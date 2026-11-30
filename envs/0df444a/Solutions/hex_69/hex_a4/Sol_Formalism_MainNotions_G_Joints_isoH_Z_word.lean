-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoH_Z_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:58:17.028531+00:00
-- url     : https://prove2.me/submissions/2dbb3dc4-13bc-48eb-bbba-be6417a7aee5

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_63.hex_10.Thm_Formalism_MainNotions_G_Joints_isoH_Z_low
import Theorems.hex_7f.hex_0a.Thm_Formalism_MainNotions_G_Joints_isoH_comm
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (E : GLOps n K V) (h : GLRel E) (lam : Fin n → ℤ) (v : V) (hv : IsHWV E lam v)
    (u : Module.End K V) (hu : u ∈ isoH_lowMon E) : ∀ a b, E a b (u v) ∈ isoH_Z E v := by
  unfold isoH_lowMon at hu
  induction hu using Submonoid.closure_induction_left with
  | one =>
    intro a b
    by_cases hab : a < b
    · rw [Module.End.one_apply, hv.2.2 a b hab]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨E a b, Submonoid.subset_closure ⟨a, b, not_lt.1 hab, rfl⟩, rfl⟩
  | mul_left F hF u' hu' ih =>
    obtain ⟨c, d, hcd, rfl⟩ := hF
    intro a b
    show E a b (E c d (u' v)) ∈ _
    rw [isoH_comm E h]
    refine Submodule.add_mem _ (isoH_Z_low E v c d hcd _ (ih a b)) (Submodule.sub_mem _ ?_ ?_)
    · split_ifs
      · exact ih a d
      · rw [LinearMap.zero_apply]; exact Submodule.zero_mem _
    · split_ifs
      · exact ih c b
      · rw [LinearMap.zero_apply]; exact Submodule.zero_mem _
end Formalism.MainNotions.G.Joints
