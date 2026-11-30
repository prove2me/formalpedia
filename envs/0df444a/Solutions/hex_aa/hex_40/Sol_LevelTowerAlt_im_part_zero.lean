-- Prove2me | solution 1 for LevelTowerAlt.im_part_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:28:57.938047+00:00
-- url     : https://prove2.me/submissions/dfd41c39-a88f-4963-8b3f-0423592c2f16

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Definitions.hex_3e.hex_1d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CommGroupMulMulEqMulInvMulMulMul
import Definitions.hex_3f.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestRest
import Definitions.hex_d2.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsotropicQuotientLattice
import Theorems.hex_16.hex_b5.Thm_LevelTowerAlt_imB_iso
import Theorems.hex_df.hex_36.Thm_LevelTowerAlt_eq_zero_of_re
import Theorems.hex_df.hex_9f.Thm_LevelTowerAlt_imB_apply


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
open LevelTowerAlt
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
variable {I : Submodule (𝓞 E) Λ}
namespace LevelTowerAlt
theorem _root_.solution (hI : IsIsoSub R.form I) {u u' : Fin g → ℂ} (hu : u ∈ Submodule.span ℝ (R.P '' I))
    (hu' : u' ∈ Submodule.span ℝ (R.P '' I)) (h : imB R u' (u + Complex.I • u') = 0) : u' = 0 := by
  rw [map_add, imB_iso R hI hu' hu, zero_add, imB_apply, ip_smul_right, Complex.I_mul_im] at h
  exact eq_zero_of_re R h
end LevelTowerAlt
