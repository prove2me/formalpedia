-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.inter_umon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:12:17.33364+00:00
-- url     : https://prove2.me/submissions/241e85a9-9214-4284-8592-d2f5e552f5a3

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_0a.hex_72.Thm_Formalism_GrowthSums_KapPrime_u2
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ} {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (E : GLOps n K V) (E' : GLOps n K W) (T : V →ₗ[K] W) (hT : ∀ a b x, T (E a b x) = E' a b (T x))
    (u : Module.End K V) (hu : u ∈ Umon E) : ∃ u' ∈ Umon E', ∀ x, T (u x) = u' (T x) := by
  unfold Umon at hu
  induction hu using Submonoid.closure_induction with
  | mem u hu =>
    obtain ⟨ab, rfl⟩ := hu
    exact ⟨E' ab.1 ab.2, Submonoid.subset_closure ⟨ab, rfl⟩, hT _ _⟩
  | one => exact ⟨1, Submonoid.one_mem _, fun x => rfl⟩
  | mul u1 u2 _ _ h1 h2 =>
    obtain ⟨v1, hv1, e1⟩ := h1
    obtain ⟨v2, hv2, e2⟩ := h2
    exact ⟨v1 * v2, Submonoid.mul_mem _ hv1 hv2, fun x => by
      rw [Module.End.mul_apply, e1, e2, Module.End.mul_apply]⟩
end Formalism.MainNotions.LemmaBAlt
