-- Prove2me | solution 1 for PositivityTheory.ThK.SplitLoc.zint_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:06:57.342959+00:00
-- url     : https://prove2.me/submissions/fd4acaef-bbfb-4b4c-92b7-f590b3c68cff

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_0f.hex_8c.Thm_PositivityTheory_ThK_SplitLoc_deep_mul_mul
import Theorems.hex_5f.hex_72.Thm_PositivityTheory_ThK_SplitLoc_deep_zpow
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GLDoubling_val_torusElt
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type} [Fintype n] [DecidableEq n]
namespace PositivityTheory.ThK.SplitLoc
theorem _root_.solution {ϖ : kˣ} (hϖ : IsUnif ϖ) (ν : kˣ →* ℂˣ) (z : ℂ) {φ : Matrix n n k → ℂ} {N : ℤ}
    (hN : ∀ x, φ x ≠ 0 → ∀ i j, Deep N (x i j)) {m : n → ℤ} {i : n} (hi : m i < N) {x y : GL n k}
    (hx : x ∈ KO k n) (hy : y ∈ KO k n) : zint ν z φ (x * torusElt k n ϖ m * y) = 0 := by
  have : φ (x * torusElt k n ϖ m * y).val = 0 := by
    by_contra h
    have h1 := deep_mul_mul (inv_mem hx) (inv_mem hy) (hN _ h) i i
    rw [← Units.val_mul, ← Units.val_mul, show x⁻¹ * (x * torusElt k n ϖ m * y) * y⁻¹ = torusElt k n ϖ m by group,
      val_torusElt, diagonal_apply_eq, deep_zpow hϖ] at h1
    omega
  rw [zint, this, zero_mul, zero_mul]
end PositivityTheory.ThK.SplitLoc
