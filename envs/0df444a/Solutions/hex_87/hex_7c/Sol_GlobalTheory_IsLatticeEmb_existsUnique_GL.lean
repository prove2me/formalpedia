-- Prove2me | solution 1 for GlobalTheory.IsLatticeEmb.existsUnique_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T17:54:05.122346+00:00
-- url     : https://prove2.me/submissions/de85fb62-cb7b-4531-b4b6-0cbd907298fb

import Mathlib
import Definitions.hex_e1.hex_8a.Def_ReciprocityTheory_SemistableReduction_TorsionNonvanishStatement
import Definitions.hex_ac.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_Imports
import Definitions.hex_18.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_HermitianLattices_ExistsZsmulMemOfIsLattice
import Theorems.hex_79.hex_fc.Thm_GlobalTheory_IsLatticeEmb_matrix_ext
import Theorems.hex_c8.hex_9d.Thm_GlobalTheory_IsLatticeEmb_exists_matrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open NumberField Matrix
open ReciprocityTheory.MultiplicativeHeights (IsLattice)
open scoped TensorProduct nonZeroDivisors
variable {r : ℕ}
variable {K : Type} [Field K] [NumberField K]
variable {M M' : Type} [AddCommGroup M] [Module (𝓞 K) M] [AddCommGroup M'] [Module (𝓞 K) M']
open GlobalTheory.IsLatticeEmb
variable {φ : M →ₗ[𝓞 K] (Fin r → K)}
namespace GlobalTheory.IsLatticeEmb
theorem _root_.solution {φ' : M' →ₗ[𝓞 K] (Fin r → K)} (h : IsLatticeEmb φ) (h' : IsLatticeEmb φ')
    (g : M ≃ₗ[𝓞 K] M') :
    ∃! γ : GL (Fin r) K, ∀ x, (γ : Matrix (Fin r) (Fin r) K) *ᵥ φ x = φ' (g x) := by
  obtain ⟨A, hA⟩ := h.exists_matrix (φ' ∘ₗ g.toLinearMap)
  obtain ⟨A', hA'⟩ := h'.exists_matrix (φ ∘ₗ g.symm.toLinearMap)
  refine ⟨⟨A, A', h'.matrix_ext fun x => ?_, h.matrix_ext fun x => ?_⟩, hA, fun γ hγ => ?_⟩
  · rw [← mulVec_mulVec, hA', one_mulVec]; simp [hA]
  · rw [← mulVec_mulVec, hA, one_mulVec]; simp [hA']
  · exact Units.ext (h.matrix_ext fun x => by rw [hγ]; exact (hA x).symm)
end GlobalTheory.IsLatticeEmb
