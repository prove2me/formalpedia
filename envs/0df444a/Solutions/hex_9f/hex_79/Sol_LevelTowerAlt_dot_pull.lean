-- Prove2me | solution 1 for LevelTowerAlt.dot_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:51:06.387154+00:00
-- url     : https://prove2.me/submissions/02a725f4-712a-4bdb-8efd-e47582d881bb

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_3e.hex_1d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CommGroupMulMulEqMulInvMulMulMul
import Definitions.hex_3f.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestRest
import Definitions.hex_d2.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsotropicQuotientLattice
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_6c.hex_20.Thm_LevelTowerAlt_ip_sum_left
import Theorems.hex_7e.hex_2e.Thm_LevelTowerAlt_ip_sum_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open LevelTowerAlt
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
variable {I : Submodule (𝓞 E) Λ}
namespace LevelTowerAlt
theorem _root_.solution {g' : ℕ} (j : (Fin g' → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (z z' : Fin g' → ℂ) :
    z ⬝ᵥ (Matrix.of fun a b => R.ip (j fun c => if b = c then 1 else 0) (j fun c => if a = c then 1 else 0)) *ᵥ
      star z' = R.ip (j z') (j z) := by
  rw [LinearMap.pi_apply_eq_sum_univ j z, LinearMap.pi_apply_eq_sum_univ j z', ip_sum_right]
  simp only [dotProduct, mulVec, Matrix.of_apply, ip_smul_right, ip_sum_left, ip_smul_left, Pi.star_apply,
    Complex.star_def, mul_comm]
end LevelTowerAlt
