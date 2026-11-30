-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.FinDim.finiteDimensional_of_isArithmetic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:11.097203+00:00
-- url     : https://prove2.me/submissions/81c13e97-978c-404e-92d8-0668e73eef45

import Mathlib
import Definitions.hex_52.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EtaSixProductDifferentiable
import Definitions.hex_2a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalModularFormCuspForm
import Theorems.hex_b5.hex_65.Thm_GlobalTheory_HeckeFamilyMatrices_FinDim_sturm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.FinDim
open Asymptotics Filter Topology Function
namespace GlobalTheory.HeckeFamilyMatrices.FinDim
theorem _root_.solution (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic] [Γ.HasDetOne]
    (k : ℤ) :
    FiniteDimensional ℂ (ModularForm Γ k) := by
  obtain ⟨m, hm⟩ := sturm Γ.strictWidthInfty_pos Γ.strictWidthInfty_mem_strictPeriods k
  refine Module.Finite.of_injective (coeffMap Γ.strictWidthInfty_pos Γ.strictWidthInfty_mem_strictPeriods k m) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  exact hm f fun n hn => congr_fun hf ⟨n, hn⟩
end GlobalTheory.HeckeFamilyMatrices.FinDim
