-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.ThetaBound.phi_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:55:04.72119+00:00
-- url     : https://prove2.me/submissions/935564c2-7e32-4035-8217-4e1e55f4c36f

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianSumOfCounting
import Definitions.hex_b2.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCount
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.ThetaBound
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.Core.ThetaBound
theorem _root_.solution {φ : (ι → A F) → ℂ} (hφ : SB φ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ N : ℕ, 0 < N ∧
      (∀ y, ‖φ y‖ ≤ C₀) ∧ ∀ y, φ y ≠ 0 → ∀ i, (N : A F) * y i ∈ Oh F := by
  obtain ⟨hlc, hcs⟩ := hφ
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hlc.continuous
  have hK : IsCompact (⋃ i, (fun y : ι → A F => y i) '' tsupport φ) :=
    isCompact_iUnion fun i => hcs.isCompact.image (continuous_apply i)
  obtain ⟨N, hN, hb⟩ := (GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F).2.2.2.2.2.2.2.2.1 _ hK
  refine ⟨max C 0, le_max_right _ _, N, hN, fun y => (hC y).trans (le_max_left _ _), fun y hy i => ?_⟩
  exact hb _ (Set.mem_iUnion.mpr ⟨i, y, subset_tsupport _ hy, rfl⟩)
end GlobalTheory.CompanionTheory.SW.Core.ThetaBound
