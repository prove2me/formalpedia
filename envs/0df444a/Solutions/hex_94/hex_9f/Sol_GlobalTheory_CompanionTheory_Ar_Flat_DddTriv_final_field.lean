-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.final_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:19.776858+00:00
-- url     : https://prove2.me/submissions/27ce11e7-f1ef-4dcf-8fbe-81006aa66bfa

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
import Theorems.hex_43.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_isUnit_sub_iff
import Theorems.hex_a5.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_UnitIn_sub_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
theorem _root_.solution {R : Subring Ω} [IsLocalRing R] {ϖ : Ω} (hϖ : ϖ ∈ R) (hn : ¬ UnitIn R ϖ) {M : Submodule R Ω}
    {αx βx αy βy dx dy m n c : Ω} (hα : αy / βy ≠ 0) (hM : M = Submodule.span R {αx / βx}) (hg : αx / βx ≠ 0)
    (hdx : UnitIn R dx) (hdy : UnitIn R dy) (hc : c ∈ R) (hm : dx - dy * m * n = ϖ * c)
    (h1 : αx = m * αy) (h2 : βy = n * βx) :
    (αx / βx) / dx ≠ 0 ∧ M = Submodule.span R {(αx / βx) / dx} ∧
      ∃ z ∈ M, (αx / βx) / dx - (αy / βy) / dy = ϖ • z := by
  have hD : UnitIn R (dy * m * n) := by
    have := UnitIn.sub_mul hϖ hn hdx hc
    rwa [← hm, sub_sub_cancel] at this
  have hm0 : m ≠ 0 := fun h => hD.1 (by simp [h])
  have hn0 : n ≠ 0 := fun h => hD.1 (by simp [h])
  have hy0 := hdy.1
  have hx0 := hdx.1
  have hαy : αy ≠ 0 := fun h => hα (by simp [h])
  have hβy : βy ≠ 0 := fun h => hα (by simp [h])
  have hβx : βx ≠ 0 := fun h => hg (by simp [h])
  have hgen : αx / βx / dx = (⟨dx⁻¹, hdx.2.2⟩ : R) • (αx / βx) := by
    change _ = dx⁻¹ * _
    rw [div_eq_mul_inv _ dx, mul_comm]
  have hu : IsUnit (⟨dx⁻¹, hdx.2.2⟩ : R) :=
    (isUnit_sub_iff _).2 ⟨inv_ne_zero hx0, hdx.2.2, by rw [inv_inv]; exact hdx.2.1⟩
  refine ⟨div_ne_zero hg hx0, ?_, (⟨-c * dx⁻¹ * (dy * m * n)⁻¹, ?_⟩ : R) • (αx / βx), ?_, ?_⟩
  · rw [hM, hgen]
    exact (Submodule.span_singleton_smul_eq hu _).symm
  · exact mul_mem (mul_mem (neg_mem hc) hdx.2.2) hD.2.2
  · rw [hM]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · change _ = ϖ * ((-c * dx⁻¹ * (dy * m * n)⁻¹) * (αx / βx))
    have e : ϖ * ((-c * dx⁻¹ * (dy * m * n)⁻¹) * (αx / βx)) =
        -(ϖ * c) * dx⁻¹ * (dy * m * n)⁻¹ * (αx / βx) := by ring
    rw [e, ← hm, h1, h2]
    field_simp
    ring
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
