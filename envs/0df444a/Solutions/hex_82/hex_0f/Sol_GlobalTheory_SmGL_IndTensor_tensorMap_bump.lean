-- Prove2me | solution 1 for GlobalTheory.SmGL.IndTensor.tensorMap_bump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:33:35.408869+00:00
-- url     : https://prove2.me/submissions/c77bc2c0-6356-4595-95a8-577dec21fe5d

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_a5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalisedInductionProductParabolicPiTensor
import Theorems.hex_4c.hex_69.Thm_GlobalTheory_SmGL_IndTensor_tensorMap_apply
import Theorems.hex_c8.hex_ba.Thm_GlobalTheory_SmGL_IndDual_bump_mul
import Theorems.hex_13.hex_4d.Thm_GlobalTheory_SmGL_IndDual_bump_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.IndDual
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.IndTensor
variable {α : Type} [Fintype α] {G V : α → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {P : ∀ i, Subgroup (G i)} (τ : ∀ i, Representation ℂ (P i) (V i))
variable (ρ : Representation ℂ (Subgroup.pi Set.univ P) (⨂[ℂ] i, V i))
  (hρ : ∀ p, ρ p = piTensor τ fun i => ⟨p.1 i, p.2 i trivial⟩)
namespace GlobalTheory.SmGL.IndTensor
theorem _root_.solution {J : ∀ i, Subgroup (G i)} (hJ : ∀ i, IsOpen (J i : Set (G i)))
    (hJ' : IsOpen (Subgroup.pi Set.univ J : Set (∀ i, G i)))
    (v : ∀ i, fixed (τ i) ((J i).subgroupOf (P i)))
    (w : fixed ρ ((Subgroup.pi Set.univ J).subgroupOf (Subgroup.pi Set.univ P)))
    (hw : w.1 = PiTensorProduct.tprod ℂ fun i => (v i).1) :
    tensorMap τ ρ hρ (PiTensorProduct.tprod ℂ fun i => bump (τ i) (hJ i) (v i)) = bump ρ hJ' w := by
  classical
  refine Subtype.ext (Subtype.ext (funext fun g => ?_))
  rw [tensorMap_apply, PiTensorProduct.map_tprod]
  rcases cell_cases (P := Subgroup.pi Set.univ P) (Subgroup.pi Set.univ J) g with h | ⟨p, j, hj, rfl⟩
  · rw [bump_zero _ _ _ h]
    have : ∃ i, g i ∉ cell (P i) (J i) := by
      by_contra! hc
      choose p hp using hc
      exact h ⟨⟨fun i => p i, fun i _ => (p i).2⟩, fun i _ => hp i⟩
    obtain ⟨i, hi⟩ := this
    exact MultilinearMap.map_coord_zero _ i (bump_zero (τ i) (hJ i) (v i) hi)
  · rw [bump_mul _ _ _ _ hj, hρ, hw, piTensor_tprod]
    congr 1
    exact funext fun i => bump_mul (τ i) (hJ i) (v i) ⟨p.1 i, p.2 i trivial⟩ (hj i trivial)
end GlobalTheory.SmGL.IndTensor
