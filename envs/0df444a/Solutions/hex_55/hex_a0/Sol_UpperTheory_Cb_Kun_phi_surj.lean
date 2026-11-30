-- Prove2me | solution 1 for UpperTheory.Cb.Kun.phi_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:46:48.75719+00:00
-- url     : https://prove2.me/submissions/48480775-c9ea-48da-8007-adfb031c8785

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
import Theorems.hex_33.hex_4c.Thm_UpperTheory_Cb_Kun_phi_tmul
import Theorems.hex_be.hex_36.Thm_UpperTheory_Cb_Kun_iL_val
import Theorems.hex_74.hex_9d.Thm_UpperTheory_Cb_Kun_pi_iL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
  {E E' E'' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [AddCommGroup E''] [Module k E'']
namespace UpperTheory.Cb.Kun
theorem _root_.solution [Fintype ι] [Fintype κ] (μ : E →ₗ[k] E' →ₗ[k] E'') (A : Finset ι → Submodule k E)
    (B : Finset κ → Submodule k E') (hA : ∀ s t, s.Nonempty → s ⊆ t → A s ≤ A t)
    (hB : ∀ s t, s.Nonempty → s ⊆ t → B s ≤ B t) (n : ℤ) (z : Finset ι × Finset κ → E'')
    (hz : z ∈ bicechC μ A B n) : ∃ t ∈ Tn (grC A hA) (grC B hB) (n + 2), phi μ A B t = z := by
  suffices h : z ∈ (Tn (grC A hA) (grC B hB) (n + 2)).map (phi μ A B) from h
  rw [← Finset.univ_sum_single z]
  refine Submodule.sum_mem _ fun x _ => ?_
  have hx := (Submodule.mem_pi.1 hz) x (Set.mem_univ _)
  split_ifs at hx with hc
  · have hle : Submodule.map₂ μ (A x.1) (B x.2) ≤
        ((Tn (grC A hA) (grC B hB) (n + 2)).map (phi μ A B)).comap (LinearMap.single k (fun _ => E'') x) := by
      rw [Submodule.map₂_le]
      intro m hm m' hm'
      refine ⟨iL A x.1 ⟨m, hm⟩ ⊗ₜ[k] iL B x.2 ⟨m', hm'⟩, Submodule.subset_span
        ⟨_, _, x.1.card, x.2.card, pi_iL A hA _ _, pi_iL B hB _ _, ?_, rfl⟩, ?_⟩
      · rw [hc.2.2]
      · rw [phi_tmul]
        funext y
        by_cases hy : y = x
        · subst hy
          simp [boxC, iL_val, hc.1, hc.2.1]
        · have : ¬ (y.1 = x.1 ∧ y.2 = x.2) := fun h => hy (Prod.ext h.1 h.2)
          by_cases h1 : y.1 = x.1
          · have h2 : y.2 ≠ x.2 := fun h => this ⟨h1, h⟩
            simp [boxC, iL_val, h2, hy, Pi.single_apply]
          · simp [boxC, iL_val, h1, hy, Pi.single_apply]
    exact hle hx
  · rw [Submodule.mem_bot] at hx
    rw [hx]
    simp
end UpperTheory.Cb.Kun
