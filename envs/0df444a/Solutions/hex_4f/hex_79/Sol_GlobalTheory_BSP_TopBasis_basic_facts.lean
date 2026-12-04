-- Prove2me | solution 1 for GlobalTheory.BSP.TopBasis.basic_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:03:04.41811+00:00
-- url     : https://prove2.me/submissions/4d3a08e5-7a1b-4b8b-bd96-44be8e7464e9

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_a3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TopologicalBasisBasicFacts
import Theorems.hex_4c.hex_7b.Thm_GlobalTheory_BSP_TopBasis_eq_zero_of_c
import Theorems.hex_5e.hex_7a.Thm_GlobalTheory_BSP_TopBasis_injective
import Theorems.hex_33.hex_3b.Thm_GlobalTheory_BSP_TopBasis_mem_map_iff
import Theorems.hex_59.hex_9b.Thm_GlobalTheory_BSP_TopBasis_exists_c_eq
import Theorems.hex_41.hex_a3.Thm_GlobalTheory_BSP_TopBasis_map_nonZeroDivisors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
namespace GlobalTheory.BSP.TopBasis
theorem _root_.solution : ∀ (S A : Type) [CommRing S] [CommRing A] (s : S →+* A) (I : Ideal S) (ι : Type) (TB : TopBasis s I ι), IsHausdorff I S → (∀ x, (∀ i, TB.c i x = 0) → x = 0) ∧ Function.Injective s ∧ (∀ (L : Ideal S) (n : ℕ), I ^ n ≤ L → ∀ x, x ∈ L.map s ↔ ∀ i, TB.c i x ∈ L) ∧ (∀ z : ι → S, (∀ n : ℕ, {i | z i ∉ I ^ n}.Finite) → ∃ x, ∀ i, TB.c i x = z i) ∧ ∀ a ∈ nonZeroDivisors S, s a ∈ nonZeroDivisors A := by
  intro S A _ _ s I ι TB hS
  exact ⟨TB.eq_zero_of_c, TB.injective, TB.mem_map_iff, TB.exists_c_eq hS, TB.map_nonZeroDivisors⟩
end GlobalTheory.BSP.TopBasis
