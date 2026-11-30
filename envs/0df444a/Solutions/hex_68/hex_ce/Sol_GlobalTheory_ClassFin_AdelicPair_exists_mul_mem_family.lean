-- Prove2me | solution 1 for GlobalTheory.ClassFin.AdelicPair.exists_mul_mem_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:07:18.072878+00:00
-- url     : https://prove2.me/submissions/38d2f720-4ad9-4d9b-9583-6dedbc84b4cf

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_95.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsFiniteAdeleLikePairElementary
import Theorems.hex_dc.hex_6a.Thm_GlobalTheory_ClassFin_AdelicPair_exists_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin
namespace GlobalTheory.ClassFin
namespace AdelicPair
theorem _root_.solution {R : Type} [CommRing R] [Algebra ℚ R] {R₀ : Subring R}
    (h : AdelicPair R R₀) (κ : Type) [Fintype κ] (r : κ → R) :
    ∃ M : ℕ, 0 < M ∧ ∀ k, (M : R) * r k ∈ R₀ := by
  classical
  choose m hm hmem using fun k => h.exists_mul_mem (r k)
  refine ⟨∏ k, m k, Finset.prod_pos fun k _ => hm k, fun k => ?_⟩
  rw [← Finset.prod_erase_mul Finset.univ m (Finset.mem_univ k), Nat.cast_mul, mul_assoc]
  exact R₀.mul_mem (natCast_mem R₀ _) (hmem k)
end AdelicPair
end GlobalTheory.ClassFin
