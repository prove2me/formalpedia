-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T17:10:41.356712+00:00
-- url     : https://prove2.me/submissions/bb5eced0-1f1c-4451-a01e-1bd3d80046a5

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix
import Theorems.hex_7c.hex_3b.Thm_UpperTheory_Esk_KernelLevelTransform_kern_eq
import Theorems.hex_5e.hex_87.Thm_UpperTheory_Esk_KernelLevelTransform_cst_nonneg
import Theorems.hex_93.hex_42.Thm_UpperTheory_Esk_KernelLevelTransform_nrm_pos
import Theorems.hex_d1.hex_83.Thm_UpperTheory_Esk_KernelLevelTransform_kap_sum
import Theorems.hex_2f.hex_8e.Thm_UpperTheory_Esk_KernelLevelTransform_norm_tm_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (hD : D.Ax) (hB : B1b) (hC : B1c) (hS : KapSum) (k : I → ℕ) (hk : ∀ v, 4 ≤ k v) (y : D.Y) :
    ∃ C, ∀ z x, ‖D.Kern k y (z, x)‖ * nrm k z ≤ C := by
  have hk1 : ∀ v, 1 ≤ k v := fun v => le_trans (by norm_num) (hk v)
  obtain ⟨C, hC'⟩ := kap_sum D hD hC hS k hk y
  refine ⟨C * (cst k * nrm k y.2), fun z x => ?_⟩
  obtain ⟨hs, hle⟩ := hC' ((x : Gf) : Gf ⧸ D.H) z
  have hn := nrm_pos k z
  have h1 : ‖D.Kern k y (z, x)‖ ≤ (∑' δ, {δ : PG F | δ • y.1 = ((x : Gf) : Gf ⧸ D.H)}.indicator
      (fun δ => Kap k z (D.act δ.out y.2)) δ) * (cst k * nrm k y.2 / nrm k z) := by
    rw [kern_eq]
    exact tsum_of_norm_bounded (hs.hasSum.mul_right _) (fun γ => norm_tm_le D hD hB k hk1 y γ z x)
  have hc : 0 ≤ cst k * nrm k y.2 := mul_nonneg (cst_nonneg k hk1) (nrm_pos k _).le
  calc ‖D.Kern k y (z, x)‖ * nrm k z ≤ (∑' δ, {δ : PG F | δ • y.1 = ((x : Gf) : Gf ⧸ D.H)}.indicator
      (fun δ => Kap k z (D.act δ.out y.2)) δ) * (cst k * nrm k y.2 / nrm k z) * nrm k z := mul_le_mul_of_nonneg_right h1 hn.le
    _ = (∑' δ, {δ : PG F | δ • y.1 = ((x : Gf) : Gf ⧸ D.H)}.indicator
      (fun δ => Kap k z (D.act δ.out y.2)) δ) * (cst k * nrm k y.2) := by field_simp
    _ ≤ C * (cst k * nrm k y.2) := mul_le_mul_of_nonneg_right hle hc
end UpperTheory.Esk.KernelLevelTransform
