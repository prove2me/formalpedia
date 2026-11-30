-- Prove2me | solution 1 for UpperTheory.Cb.bicech_cohomology_kunneth_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:16.527234+00:00
-- url     : https://prove2.me/submissions/579e9c9b-67f1-4f30-a368-2d50424f2772

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
import Theorems.hex_35.hex_23.Thm_UpperTheory_Cb_Kun_tensor_kunneth
import Theorems.hex_89.hex_1e.Thm_UpperTheory_Cb_Kun_phi_Dt
import Theorems.hex_8b.hex_31.Thm_UpperTheory_Cb_Kun_phi_inj
import Theorems.hex_5a.hex_63.Thm_UpperTheory_Cb_Kun_phi_mem
import Theorems.hex_55.hex_a0.Thm_UpperTheory_Cb_Kun_phi_surj
import Theorems.hex_dc.hex_fd.Thm_UpperTheory_Cb_Kun_fin_family
import Theorems.hex_05.hex_34.Thm_UpperTheory_Cb_Kun_phi_boxes
import Theorems.hex_1c.hex_e6.Thm_UpperTheory_Cb_Kun_boxes_smul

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
open UpperTheory.Cb.Kun
namespace UpperTheory.Cb
theorem _root_.solution : ∀ (k : Type) [Field k] (ι κ : Type) [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ] (E E' E'' : Type) [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [AddCommGroup E''] [Module k E''] (μ : E →ₗ[k] E' →ₗ[k] E'') (A : Finset ι → Submodule k E) (B : Finset κ → Submodule k E'), (∀ s t, s.Nonempty → s ⊆ t → A s ≤ A t) → (∀ s t, s.Nonempty → s ⊆ t → B s ≤ B t) → Disjoint₂ μ A B → ∀ (n : ℤ), ∀ z ∈ (bicech μ A B).Z n, ∃ (m : ℕ) (p : Fin m → ℤ) (a : Fin m → Finset ι → E) (b : Fin m → Finset κ → E'), (∀ l, a l ∈ (cech A).Z (p l) ∧ b l ∈ (cech B).Z (n - p l)) ∧ z - ∑ l, boxC μ (a l) (b l) ∈ (bicech μ A B).B n := by
  intro k _ ι κ _ _ _ _ E E' E'' _ _ _ _ _ _ μ A B hA hB hD n z hz
  obtain ⟨hzC, hzD⟩ := Submodule.mem_inf.1 hz
  obtain ⟨t, ht, rfl⟩ := phi_surj μ A B hA hB n z hzC
  have hDt : Dt (grC A hA) (grC B hB) t = 0 := by
    apply phi_inj μ A B hD
    rw [phi_Dt, map_zero]
    exact hzD
  obtain ⟨s, hs, hu⟩ := tensor_kunneth (grC A hA) (grC B hB) (n + 2) t ht hDt
  obtain ⟨m, f, hf, hsum⟩ := fin_family _ (boxes_smul μ A B n) (phi_boxes μ A B hA hB n _ hu)
  choose p a b ha hb hfe using hf
  refine ⟨m, p, a, b, fun l => ⟨ha l, hb l⟩, ?_⟩
  have h1 : n + 2 - 1 = n - 1 + 2 := by ring
  rw [h1] at hs
  refine ⟨phi μ A B s, phi_mem μ A B hA hB (n - 1) s hs, ?_⟩
  have h2 : ∑ l, boxC μ (a l) (b l) = phi μ A B t - biD k ι κ E'' (phi μ A B s) := by
    rw [← phi_Dt μ A B hA hB, ← map_sub, hsum]
    exact Finset.sum_congr rfl fun l _ => (hfe l).symm
  rw [h2]
  show biD k ι κ E'' (phi μ A B s) = _
  abel
end UpperTheory.Cb
