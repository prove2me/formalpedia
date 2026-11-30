-- Prove2me | solution 1 for GlobalTheory.SBInvSpan.boxInd_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:38:49.620063+00:00
-- url     : https://prove2.me/submissions/0d3af9cd-3f53-40f7-b1fc-0a4196ca21c3

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
import Theorems.hex_47.hex_e1.Thm_GlobalTheory_SBInvSpan_int_add
import Theorems.hex_7e.hex_63.Thm_GlobalTheory_SBInvSpan_int_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
open GlobalTheory GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m p : Type} [Fintype m] [Fintype p]
open Classical
namespace GlobalTheory.SBInvSpan
theorem _root_.solution {t : k} {X₁ X₂ : Matrix m p k} (h : ∀ i j, (t⁻¹ • (X₁ - X₂)) i j ∈ 𝒪[k]) :
    boxInd t X₁ = boxInd t X₂ := by
  funext Z
  simp only [boxInd]
  refine if_congr ⟨fun hZ => ?_, fun hZ => ?_⟩ rfl rfl
  · have e : t⁻¹ • (Z - X₂) = t⁻¹ • (Z - X₁) + t⁻¹ • (X₁ - X₂) := by rw [← smul_add]; congr 1; abel
    rw [e]; exact int_add hZ h
  · have e : t⁻¹ • (Z - X₁) = t⁻¹ • (Z - X₂) + -(t⁻¹ • (X₁ - X₂)) := by
      rw [← smul_neg, ← smul_add]; congr 1; abel
    rw [e]; exact int_add hZ (int_neg h)
end GlobalTheory.SBInvSpan
