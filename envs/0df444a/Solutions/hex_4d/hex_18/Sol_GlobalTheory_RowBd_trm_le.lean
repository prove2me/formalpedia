-- Prove2me | solution 1 for GlobalTheory.RowBd.trm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:15:27.519163+00:00
-- url     : https://prove2.me/submissions/f4d46b62-c231-4b43-ac11-3abc0f93fe0f

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FirstDiffStatement
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinLatticeRowDifferenceSummableBound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.RowBd
namespace GlobalTheory.RowBd
theorem _root_.solution {j : ℕ} (hj : 1 ≤ j) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) {z : ℂ} (hz : z = 0 ∨ μ ≤ ‖z‖) : ‖trm j s z‖ ≤ (μ ^ (j + 2))⁻¹ := by
  have hB : 1 ≤ (μ ^ (j + 2))⁻¹ := (one_le_inv₀ (pow_pos hμ0 _)).mpr (pow_le_one₀ hμ0.le hμ1)
  rcases hz with rfl | hz
  · simp [trm, zero_pow (by omega : j ≠ 0)]
    positivity
  set t := ‖z‖ with ht
  have ht0 : 0 < t := hμ0.trans_le hz
  have hn : ‖trm j s z‖ = (t ^ j)⁻¹ * t ^ (-2 * s) := by
    simp only [trm, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), ht]
  rw [hn]
  rcases le_or_gt 1 t with h1 | h1
  · have a1 : t ^ (-2 * s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    have a2 : (t ^ j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
    have a3 : 0 ≤ t ^ (-2 * s) := Real.rpow_nonneg ht0.le _
    calc (t ^ j)⁻¹ * t ^ (-2 * s) ≤ 1 * 1 := mul_le_mul a2 a1 a3 zero_le_one
      _ ≤ _ := by linarith
  · have a1 : t ^ (-2 * s) ≤ t ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 h1.le (by linarith)
    have a3 : t ^ (-2:ℝ) = (t ^ 2)⁻¹ := by rw [Real.rpow_neg ht0.le]; norm_cast
    have a4 : 0 ≤ (t ^ j)⁻¹ := by positivity
    calc (t ^ j)⁻¹ * t ^ (-2 * s) ≤ (t ^ j)⁻¹ * (t ^ 2)⁻¹ := by
          rw [← a3]; exact mul_le_mul_of_nonneg_left a1 a4
      _ = (t ^ (j + 2))⁻¹ := by rw [pow_add, mul_inv]
      _ ≤ (μ ^ (j + 2))⁻¹ := inv_anti₀ (pow_pos hμ0 _) (pow_le_pow_left₀ hμ0.le hz _)
end GlobalTheory.RowBd
