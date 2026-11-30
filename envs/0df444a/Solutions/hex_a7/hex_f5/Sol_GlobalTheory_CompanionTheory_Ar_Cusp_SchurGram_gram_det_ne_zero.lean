-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram.gram_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:10:25.421983+00:00
-- url     : https://prove2.me/submissions/d49bd14c-900b-4ca6-b717-dcf60f9c1ad8

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_1b.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientFamilyEigenFrame
import Theorems.hex_1e.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_ip_smul_right
import Theorems.hex_4d.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_ip_smul_left
import Theorems.hex_78.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_ip_sum_right
import Theorems.hex_ce.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_ip_sum_left
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_eq_zero_of_ip_self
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
  GroundTheory.Heights₂.Heights.Regular
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
theorem _root_.solution {r : ℕ} (w : Fin r → Fin g → ℂ) (hw : LinearIndependent ℂ w) : (R.gram w).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hAc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have h1 : ∀ a, R.ip (w a) (∑ b, c b • w b) = 0 := fun a => by
    have e := congrFun hAc a
    rw [ip_sum_right]
    simp only [ip_smul_right]
    simpa [mulVec, dotProduct, RiemLat.gram, mul_comm] using e
  have h2 : R.ip (∑ b, c b • w b) (∑ b, c b • w b) = 0 := by
    rw [ip_sum_left]
    simp only [ip_smul_left, h1, mul_zero, Finset.sum_const_zero]
  exact hc (funext (Fintype.linearIndependent_iff.mp hw c (eq_zero_of_ip_self R _ h2)))
end GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
