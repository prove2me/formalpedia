-- Prove2me | solution 1 for UpperTheory.Cb.Kun.phi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:37:24.312997+00:00
-- url     : https://prove2.me/submissions/c8153918-9f23-4f18-b7b5-40504fd978d7

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
import Theorems.hex_33.hex_4c.Thm_UpperTheory_Cb_Kun_phi_tmul
import Theorems.hex_53.hex_60.Thm_UpperTheory_Cb_Kun_val_of_pi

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
    (hB : ∀ s t, s.Nonempty → s ⊆ t → B s ≤ B t) (n : ℤ) (t : coch A ⊗[k] coch B)
    (ht : t ∈ Tn (grC A hA) (grC B hB) (n + 2)) : phi μ A B t ∈ bicechC μ A B n := by
  refine Submodule.span_induction (p := fun x _ => phi μ A B x ∈ bicechC μ A B n) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨a, b, p, q, hp, hq, hn, rfl⟩
    rw [phi_tmul]
    refine Submodule.mem_pi.2 fun x _ => ?_
    split_ifs with hx
    · exact Submodule.apply_mem_map₂ _ ((mem_coch.1 a.2).2 x.1) ((mem_coch.1 b.2).2 x.2)
    · rw [Submodule.mem_bot]
      show μ (a.1 x.1) (b.1 x.2) = 0
      rcases x.1.eq_empty_or_nonempty with h1 | h1
      · rw [h1, (mem_coch.1 a.2).1]
        simp
      rcases x.2.eq_empty_or_nonempty with h2 | h2
      · rw [h2, (mem_coch.1 b.2).1]
        simp
      by_cases h3 : x.1.card = p
      · by_cases h4 : x.2.card = q
        · refine absurd ⟨h1, h2, ?_⟩ hx
          rw [h3, h4]
          linarith
        · rw [val_of_pi hB hq h4]
          simp
      · rw [val_of_pi hA hp h3]
        simp
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ _ hx
end UpperTheory.Cb.Kun
