-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.shifted_binomial_preserves_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:35:18.825054+00:00
-- url     : https://prove2.me/submissions/5c3a1629-0aaa-4996-b45c-c8f9258f275a

import Definitions.hex_14.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantDenominatorEllPBound
import Definitions.hex_24.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralEnvelopingPreservesSubmodule
import Theorems.hex_e7.hex_bd.Thm_Formalism_MainNotions_G_GLWeightTheory_intCast_smul_mem_submodule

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
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {E : GLOps n (KK O) V} {M : Submodule O V} (hM : UZStable (O := O) E M) (a : Fin n) (c : ℤ)
    (d : ℕ) {x : V} (hx : x ∈ M) : shiftedBinomialOperator E a c d x ∈ M := by
  unfold UZStable at hM
  unfold shiftedBinomialOperator
  rw [LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro ij _
  rw [LinearMap.smul_apply]
  exact intCast_smul_mem_submodule M _ (hM _ (Or.inr ⟨a, ij.1, rfl⟩) x hx)
end Formalism.MainNotions.G.GLWeightTheory
