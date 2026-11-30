-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.findim_weights_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:00:20.397359+00:00
-- url     : https://prove2.me/submissions/ba2e4d7d-9793-4cb4-acf3-35851377d39f

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalEigen
import Theorems.hex_e1.hex_ed.Thm_Formalism_MainNotions_G_GLWeightTheory_mem_weightSpace_iff_diagonal_eigen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution [CharZero K] [FiniteDimensional K V] (E : GLOps n K V) : WeightsBounded E := by
  classical
  have hfin : ∀ a, Set.Finite {t : ℤ | (E a a).HasEigenvalue (t : K)} := fun a =>
    (Module.End.finite_hasEigenvalue (E a a)).preimage
      (fun x _ y _ h => by exact_mod_cast h)
  have hT : Set.Finite (⋃ a, {t : ℤ | (E a a).HasEigenvalue (t : K)}) := Set.finite_iUnion hfin
  obtain ⟨m, hm⟩ := (hT.image Int.natAbs).bddAbove
  refine ⟨m, fun ν hν a => ?_⟩
  have hev : (E a a).HasEigenvalue ((ν a : ℤ) : K) := by
    rw [Module.End.hasEigenvalue_iff]
    obtain ⟨x, hx, hx0⟩ := Submodule.ne_bot_iff _ |>.mp hν
    rw [mem_weightSpace_iff_diagonal_eigen] at hx
    rw [Submodule.ne_bot_iff]
    exact ⟨x, Module.End.mem_eigenspace_iff.mpr (hx a), hx0⟩
  have := hm ⟨ν a, Set.mem_iUnion.mpr ⟨a, hev⟩, rfl⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this
end Formalism.MainNotions.G.GLWeightTheory
