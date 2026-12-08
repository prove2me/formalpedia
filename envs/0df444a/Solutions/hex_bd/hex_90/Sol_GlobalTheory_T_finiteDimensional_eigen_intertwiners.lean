-- Prove2me | solution 1 for GlobalTheory.T.finiteDimensional_eigen_intertwiners
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:08:29.513429+00:00
-- url     : https://prove2.me/submissions/c48e4cff-4932-41c3-b32b-b38b22757804

import Mathlib
import Definitions.hex_3f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalEigenIntertwiners
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_cb.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalEigenIntertwinersStatement
import Theorems.hex_eb.hex_24.Thm_GlobalTheory_AutGrowth_finiteDimensional_capEigen_maps
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.AutomorphicFormsFiniteGL → ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ (W : Submodule ℂ (Sm E a)) (hW : ∀ k, ∀ w ∈ W, cptRep E a k w ∈ W), FiniteDimensional ℂ W → ∀ (c : (E →+* ℂ) → ℂ → ℂ) (N : Submodule ℂ (W →ₗ[ℂ] Sm E a)), N ≤ maps L W hW → (∀ T ∈ N, ∀ τ u, cap τ u ∘ₗ T = c τ u • T) → FiniteDimensional ℂ N := by
  first | exact @GlobalTheory.AutGrowth.finiteDimensional_capEigen_maps | exact GlobalTheory.AutGrowth.finiteDimensional_capEigen_maps | (intros; apply GlobalTheory.AutGrowth.finiteDimensional_capEigen_maps <;> assumption)
end _root_.GlobalTheory.T
