-- Prove2me | solution 1 for GlobalTheory.T.stone_weierstrass_finite_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:46:02.204665+00:00
-- url     : https://prove2.me/submissions/57c3bf8a-7382-44eb-9ca8-81bc057d81a1

import Mathlib
import Definitions.hex_fb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneWeierstrassFiniteRep
import Mathlib
import Definitions.hex_28.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneWeierstrassFiniteRepStatement
import Theorems.hex_34.hex_6f.Thm_GlobalTheory_exists_equivariant_mem_subalgebra_of_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (Q : Subgroup G), IsCompact (Q : Set G) →
    ∀ (d : ℕ) (ρ : Q →* Matrix (Fin d) (Fin d) ℂ), Continuous ρ → ∀ A : Subalgebra ℂ (G → ℂ), (∀ f ∈ A, Continuous f) → (∀ f ∈ A, star f ∈ A) →
      (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∃ f ∈ A, f x ≠ f y) →
      (∀ f ∈ A, ∃ V : Submodule ℂ (G → ℂ), FiniteDimensional ℂ V ∧ f ∈ V ∧ (∀ w ∈ V, w ∈ A) ∧ ∀ w ∈ V, ∀ q ∈ Q, (fun g => w (q * g)) ∈ V) →
      ∀ v : Fin d → ℂ, ∃ f : Fin d → G → ℂ, (∀ i, f i ∈ A) ∧ (∀ i, f i 1 = v i) ∧
        ∀ (q : Q) (g : G), (fun i => f i ((q : G) * g)) = Matrix.mulVec (ρ q) (fun i => f i g) := by
  first | exact @GlobalTheory.exists_equivariant_mem_subalgebra_of_compact | exact GlobalTheory.exists_equivariant_mem_subalgebra_of_compact | (intros; apply GlobalTheory.exists_equivariant_mem_subalgebra_of_compact <;> assumption)
end _root_.GlobalTheory.T
