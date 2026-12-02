-- Prove2me | solution 1 for SymCircMM.corollary_4_11_treeAut_mm_theta_cube
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:52:52.552427+00:00
-- url     : https://prove2.me/submissions/d8513f2b-30d8-40ed-8ce7-a5af3d48b333
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4a.hex_55.Def_SymCircMM_Circuit_IsGSymmetric
import Definitions.hex_56.hex_4f.Def_SymCircMM_treeAut
import Theorems.hex_8f.hex_cf.Thm_SymCircMM_corollary_4_10_abelian_transitive
import Theorems.hex_ac.hex_a3.Thm_SymCircMM_proposition_2_11_abelian_transitive_subgroups
import Theorems.hex_dd.hex_f3.Thm_SymCircMM_theorem_2_14_dk_symmetry_group

section
set_option autoImplicit false

namespace SymCircMM

theorem chk_corollary_4_11_treeAut_mm_theta_cube (F : Type) [Field F] (hF : ringChar F ≠ 2) (k : ℕ) :
    (∀ {γ : Type} [Fintype γ] (C : Circuit F (MMVar (Leaf k)) γ),
        C.IsGSymmetric (treeAut k) → C.ComputesMM → (2 ^ k) ^ 3 ≤ 2 * C.size) ∧
    (∃ (γ : Type) (_ : Fintype γ) (C : Circuit F (MMVar (Leaf k)) γ) (out : Leaf k × Leaf k → γ),
        C.IsGSymmetricStrict (treeAut k) out ∧ C.ComputesMMAt out ∧
        C.size ≤ 4 * (2 ^ k) ^ 3 - 2 * (2 ^ k) ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro γ _ C hsym hmm
    obtain ⟨H₁, H₂, h1, h2, -, -, -, hab1, -, htr1, -⟩ := proposition_2_11_abelian_transitive_subgroups k
    have hn : ((Fintype.card (Leaf k) : ℕ) : F) ≠ 0 := by
      have hc : Fintype.card (Leaf k) = 2 ^ k := by simp [Leaf]
      rw [hc]
      push_cast
      apply pow_ne_zero
      intro h2F
      have : ringChar F = 2 := ringChar.eq_iff.mpr ((CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by exact_mod_cast h2F))
      exact hF this
    have hsymH : C.IsGSymmetric H₁ := fun σ hσ => hsym σ (h1 hσ)
    have := (corollary_4_10_abelian_transitive (F := F) H₁ hab1 htr1 hn).1 C hsymH hmm
    have hc : Fintype.card (Leaf k) = 2 ^ k := by simp [Leaf]
    rwa [hc] at this
  · classical
    refine ⟨_, inferInstance, dk F k, dkOut k, ?_, ?_, ?_⟩
    · exact (theorem_2_14_dk_symmetry_group F k).2.2.2.2.2
    · exact (theorem_2_14_dk_symmetry_group F k).2.1
    · exact le_of_eq (theorem_2_14_dk_symmetry_group F k).2.2.1

end SymCircMM
end

theorem solution : type_of% @SymCircMM.chk_corollary_4_11_treeAut_mm_theta_cube := @SymCircMM.chk_corollary_4_11_treeAut_mm_theta_cube
