-- Prove2me | solution 1 for GlobalTheory.T.exists_self_dual_lattice_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:24:31.512469+00:00
-- url     : https://prove2.me/submissions/96e32ade-b9be-43c7-a5dc-4a5dee1544b6

import Mathlib
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeAdelic
import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_87.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeAdelicStatement
import Theorems.hex_ec.hex_13.Thm_GlobalTheory_MaxEvenLat_exists_maximal_even_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (σ : A →+* A), (∀ a, σ (σ a) = a) →
    ∀ R : Subring A, IsCompact (R : Set A) → IsOpen (R : Set A) → (∀ a ∈ R, σ a ∈ R) → (∀ a : A, ∃ N : ℕ, N ≠ 0 ∧ (N : A) * a ∈ R) →
    (∀ N : ℕ, N ≠ 0 → IsUnit (N : A)) →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) A), (∀ i j, σ (J j i) = J i j) → IsUnit J.det →
    ∃ L : Submodule R (Fin n → A), L.FG ∧ IsOpen (L : Set (Fin n → A)) ∧ IsCompact (L : Set (Fin n → A)) ∧
      (∀ u ∈ L, ∀ v ∈ L, Formalism.UG.hform σ J u v ∈ R) ∧ (∀ u ∈ L, ∃ b ∈ R, Formalism.UG.hform σ J u u = b + σ b) ∧
      ∀ x : Fin n → A, Formalism.UG.hform σ J x x = 0 → (∀ v ∈ L, Formalism.UG.hform σ J x v ∈ R) → x ∈ L := by
  first | exact @GlobalTheory.MaxEvenLat.exists_maximal_even_lattice | exact GlobalTheory.MaxEvenLat.exists_maximal_even_lattice | (intros; apply GlobalTheory.MaxEvenLat.exists_maximal_even_lattice <;> assumption)
end _root_.GlobalTheory.T
