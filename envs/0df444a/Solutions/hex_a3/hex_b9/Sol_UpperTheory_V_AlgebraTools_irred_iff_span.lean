-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.irred_iff_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T22:39:30.286548+00:00
-- url     : https://prove2.me/submissions/1d132a2a-087f-421d-8f74-17c4edc170b5

import Mathlib
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_07.hex_ef.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanMapRingHomEqTop
import Definitions.hex_85.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleOfSpanningMatrices
import Definitions.hex_25.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IrredIffSpan
import Theorems.hex_6c.hex_8b.Thm_KStar_Schema_span_eq_top_of_irreducible
import Theorems.hex_87.hex_46.Thm_KStar_Schema_span_eq_top_of_residue
import Theorems.hex_89.hex_62.Thm_UpperTheory_Reformulated_B_IrreducibleOfSpanningMatrices_irreducible_of_span_eq_top
import Theorems.hex_6c.hex_75.Thm_UpperTheory_Reformulated_B_Qe1_span_map_ringHom_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Polynomial Matrix IsLocalRing TensorProduct
private theorem irreducible_of_span_eq_top {K G ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (f : G → Matrix ι ι K) (h : Submodule.span K (Set.range f) = ⊤) (N : Submodule K (ι → K))
    (hN : ∀ g, ∀ v ∈ N, (f g).mulVec v ∈ N) : N = ⊥ ∨ N = ⊤ :=
  _root_.UpperTheory.Reformulated.B.IrreducibleOfSpanningMatrices.irreducible_of_span_eq_top f h N hN
private theorem span_map_ringHom_eq_top {k K G ι : Type} [Field k] [Field K] [Fintype ι] [DecidableEq ι]
    (φ : k →+* K) (f : G → Matrix ι ι k) (h : Submodule.span k (Set.range f) = ⊤) :
    Submodule.span K (Set.range fun g => (f g).map φ) = ⊤ :=
  _root_.UpperTheory.Reformulated.B.Qe1.span_map_ringHom_eq_top φ f h
end

set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution :
    ∀ {k K G : Type} [Field k] [IsAlgClosed k] [Field K] [Group G] {ι : Type} [Fintype ι] [DecidableEq ι] (φ : k →+* K) (ρ : G →* Matrix ι ι k), ((∀ N : Submodule k (ι → k), (∀ g, ∀ v ∈ N, (ρ g).mulVec v ∈ N) → N = ⊥ ∨ N = ⊤) ↔ Submodule.span k (Set.range ρ) = ⊤) ∧ (Submodule.span k (Set.range ρ) = ⊤ ↔ Submodule.span K (Set.range fun g => (ρ g).map φ) = ⊤) ∧ (Submodule.span K (Set.range fun g => (ρ g).map φ) = ⊤ → ∀ N : Submodule K (ι → K), (∀ g, ∀ v ∈ N, ((ρ g).map φ).mulVec v ∈ N) → N = ⊥ ∨ N = ⊤) := by
  intro k K G _ _ _ _ ι _ _ φ ρ
  refine ⟨⟨KStar.Schema.span_eq_top_of_irreducible ρ, fun h N hN => irreducible_of_span_eq_top ρ h N hN⟩,
    ⟨span_map_ringHom_eq_top φ ρ, fun h => ?_⟩, fun h N hN => irreducible_of_span_eq_top _ h N hN⟩
  refine KStar.Schema.span_eq_top_of_residue φ ?_ _ ?_
  · rw [IsLocalRing.maximalIdeal_eq_bot]
    exact (RingHom.injective_iff_ker_eq_bot φ).mp φ.injective
  · rw [← Set.range_comp]
    exact h
end UpperTheory.V.AlgebraTools
