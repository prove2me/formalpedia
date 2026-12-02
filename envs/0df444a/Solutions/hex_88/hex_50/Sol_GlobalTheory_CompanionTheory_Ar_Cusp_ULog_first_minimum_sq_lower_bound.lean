-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ULog.first_minimum_sq_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:17:22.560308+00:00
-- url     : https://prove2.me/submissions/3f637fb9-daf7-4916-841e-baf881b8d36d

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_b2.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormLowerBoundNearCusp
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ULog
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ULog
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
    [Module (𝓞 E) Λ] [Nontrivial Λ] (R : RiemLat E g Λ) {T : ℝ} (hT : 0 < T)
    (h : ∀ v : Λ, v ≠ 0 → 1 ≤ T * R.normSq v) : 0 < R.lam1 ∧ 1 ≤ T * R.lam1 ^ 2 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Λ)
  have hlow : Real.sqrt T⁻¹ ≤ R.lam1 := by
    refine le_csInf ⟨_, v₀, hv₀, rfl⟩ ?_
    rintro x ⟨v, hv, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    rw [inv_le_iff_one_le_mul₀ hT, mul_comm]
    exact h v hv
  have hs : 0 < Real.sqrt T⁻¹ := Real.sqrt_pos.2 (inv_pos.2 hT)
  have hpos : 0 < R.lam1 := lt_of_lt_of_le hs hlow
  refine ⟨hpos, ?_⟩
  have h2 : T⁻¹ ≤ R.lam1 ^ 2 := by
    have := pow_le_pow_left₀ hs.le hlow 2
    rwa [Real.sq_sqrt (inv_pos.2 hT).le] at this
  calc (1 : ℝ) = T * T⁻¹ := (mul_inv_cancel₀ hT.ne').symm
    _ ≤ T * R.lam1 ^ 2 := mul_le_mul_of_nonneg_left h2 hT.le
end GlobalTheory.CompanionTheory.Ar.Cusp.ULog
