-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.wt_comp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:45:02.189054+00:00
-- url     : https://prove2.me/submissions/14f59c94-a654-459d-a55d-b58839252abf

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_3a.hex_bc.Thm_Formalism_MainNotions_G_Joints_isoW_mem_weightSp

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
theorem _root_.solution (E : GLOps n K V) [CharZero K] (W : Submodule K V) (hW : ∀ a, ∀ x ∈ W, E a a x ∈ W) :
    ∀ (T : Finset (Fin n → ℤ)) (f : (Fin n → ℤ) → V), (∀ mu ∈ T, f mu ∈ weightSp E mu) →
      ∑ mu ∈ T, f mu ∈ W → ∀ mu ∈ T, f mu ∈ W := by
  classical
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro f hf hs mu hmu
    by_cases hT : ∃ nu ∈ T, nu ≠ mu
    · obtain ⟨nu, hnu, hne⟩ := hT
      obtain ⟨a, ha⟩ : ∃ a, nu a ≠ mu a := by
        by_contra h
        push Not at h
        exact hne (funext h)
      have hy : ∑ k ∈ T.erase nu, ((k a : K) - (nu a : K)) • f k ∈ W := by
        have h1 : E a a (∑ k ∈ T, f k) - (nu a : K) • ∑ k ∈ T, f k ∈ W :=
          W.sub_mem (hW a _ hs) (W.smul_mem _ hs)
        have h2 : E a a (∑ k ∈ T, f k) - (nu a : K) • ∑ k ∈ T, f k = ∑ k ∈ T, ((k a : K) - (nu a : K)) • f k := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [(isoW_mem_weightSp E k (f k)).1 (hf k hk) a, sub_smul]
        rw [h2, ← Finset.add_sum_erase T _ hnu, sub_self, zero_smul, zero_add] at h1
        exact h1
      have h3 := ih (T.erase nu) (Finset.erase_ssubset hnu) (fun k => ((k a : K) - (nu a : K)) • f k)
        (fun k hk => Submodule.smul_mem _ _ (hf k (Finset.mem_of_mem_erase hk))) hy mu
        (Finset.mem_erase.2 ⟨Ne.symm hne, hmu⟩)
      have hc : ((mu a : K) - (nu a : K)) ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast (Ne.symm ha)
      have h4 := W.smul_mem ((mu a : K) - (nu a : K))⁻¹ h3
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h4
    · push Not at hT
      have h5 : T = {mu} := Finset.eq_singleton_iff_unique_mem.2 ⟨hmu, hT⟩
      rw [h5, Finset.sum_singleton] at hs
      exact hs
end Formalism.MainNotions.G.Joints
