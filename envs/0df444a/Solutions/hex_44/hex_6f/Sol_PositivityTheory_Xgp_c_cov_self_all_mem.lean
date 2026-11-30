-- Prove2me | solution 1 for PositivityTheory.Xgp.c_cov_self.all_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:08:34.754315+00:00
-- url     : https://prove2.me/submissions/3b669815-72b9-405b-833e-3f264e658a8c

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ce.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactor
import Definitions.hex_75.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPoint
import Definitions.hex_86.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeUnderFieldMap
import Definitions.hex_56.hex_0e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorSingle
import Theorems.hex_62.hex_d4.Thm_PositivityTheory_Xgp_c_cov_self_minor_single
import Theorems.hex_5f.hex_91.Thm_PositivityTheory_Xgp_c_cov_self_minor_mem
import Theorems.hex_73.hex_1b.Thm_PositivityTheory_Xgp_c_cov_self_step_mem
import Theorems.hex_37.hex_7e.Thm_PositivityTheory_Xgp_c_cov_self_nonstep_mem
import Theorems.hex_97.hex_51.Thm_PositivityTheory_Xgp_c_cov_self_w_mem
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_69.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_minorIJ_one
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_e4.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul_of_support
import Theorems.hex_b2.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_support_wIdx
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_cov_self
open GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} {N j : ℕ} (M : FlagModel y Ψ N j)
variable {M} {F₁ F₂ : FrameData ι Ψ N M.Ω M.blk}
variable {zb : (Σ k, baseIdx ι M.blk k) → ℂ}
namespace PositivityTheory.Xgp.c_cov_self
theorem _root_.solution (hz : zb ∈ mcPts (mCoordIdeal M.x)) (h₁ : M.IsFrame F₁) (h₂ : M.IsFrame F₂)
    (g₁ : M.GoodAt F₁ (mCoordIdeal zb)) (g₂ : M.GoodAt F₂ (mCoordIdeal zb)) (τ : Ψ) (a b : Fin N) :
    RegAt M.x (mCoordIdeal zb) (((F₁.T τ)⁻¹ * F₂.T τ) a b) := by
  have hj := M.j_le
  have hu₁ : IsUnit (F₁.T τ).det := (h₁.1 τ).2.isUnit
  have hu₂ : IsUnit (F₂.T τ).det := (h₂.1 τ).2.isUnit
  have hS : IsBlockDiag j ((F₁.T τ)⁻¹ * F₂.T τ) := ((h₁.1 τ).1.inv hu₁).mul (h₂.1 τ).1
  show _ ∈ regRing M.x zb
  by_cases hab : ((a : ℕ) < N - j ↔ (b : ℕ) < N - j)
  swap
  · rw [hS a b hab]; exact Subring.zero_mem _
  by_cases ha : (a : ℕ) < N - j
  swap
  · exact w_mem hz h₁ h₂ g₁ g₂ τ a (by simp [wIdx]; omega) b (by simp [wIdx]; omega)
  have hb := hab.1 ha
  have hd : minorIJ ((F₂.T τ)⁻¹ * F₁.T τ) (wIdx N j) (wIdx N j) ∈ regRing M.x zb :=
    minor_mem _ (w_mem hz h₂ h₁ g₂ g₁ τ)
  have hone : minorIJ ((F₂.T τ)⁻¹ * F₁.T τ) (wIdx N j) (wIdx N j) *
      minorIJ ((F₁.T τ)⁻¹ * F₂.T τ) (wIdx N j) (wIdx N j) = 1 := by
    rw [← MinorCalc.minorIJ_mul_of_support _ _ _ _ (MinorCalc.support_wIdx hS), Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ hu₁, Matrix.nonsing_inv_mul _ hu₂, CPts.minorIJ_one]
  suffices h : minorIJ ((F₁.T τ)⁻¹ * F₂.T τ) (wIdx N j) (wIdx N j) * ((F₁.T τ)⁻¹ * F₂.T τ) a b ∈ regRing M.x zb by
    have := Subring.mul_mem _ hd h
    rwa [← mul_assoc, hone, one_mul] at this
  let i : Fin N := ⟨j, by omega⟩
  by_cases h1 : j + 1 = N
  · have hab : b = a := Fin.ext (by omega)
    subst hab
    have hO : omIdx N j = {b} := by
      ext c
      simp only [omIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    have := nonstep_mem hz h₁ h₂ g₁ g₂ τ i fun h => h.2 h1
    unfold detFac at this
    rwa [if_pos (by simp only [i]; omega), if_pos h1, hO, minor_single] at this
  · have hrow : ∀ c : Fin N, (c : ℕ) < N - j → IsStepRows N j i {c} := by
      intro c hc
      have hs : stepCols N j i = {⟨0, by omega⟩} := by
        ext c
        simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, i]
        rw [if_neg (by omega)]
        omega
      refine ⟨by rw [hs]; rfl, ?_⟩
      rw [if_neg (by simp only [i]; omega)]
      exact Finset.singleton_subset_iff.2 (by simpa [omIdx] using hc)
    have := step_mem hz h₁ h₂ g₁ g₂ τ i ⟨by simp only [i]; omega, h1⟩ (hrow a ha) (hrow b hb)
    unfold detFac at this
    rwa [if_pos (by simp only [i]; omega), if_neg h1, mul_one, minor_single] at this
end PositivityTheory.Xgp.c_cov_self
