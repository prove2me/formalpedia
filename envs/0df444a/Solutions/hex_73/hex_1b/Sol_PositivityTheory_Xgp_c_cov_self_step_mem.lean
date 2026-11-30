-- Prove2me | solution 1 for PositivityTheory.Xgp.c_cov_self.step_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:19:31.537105+00:00
-- url     : https://prove2.me/submissions/7f4b6a6a-a51d-4dcc-b19a-3da0156b60e0

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ce.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactor
import Definitions.hex_75.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtPoint
import Definitions.hex_86.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeUnderFieldMap
import Definitions.hex_56.hex_0e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorSingle
import Theorems.hex_88.hex_bc.Thm_PositivityTheory_Xgp_c_cov_self_regAt_of_val
import Theorems.hex_b9.hex_63.Thm_PositivityTheory_Xgp_c_cov_self_rel
import Theorems.hex_43.hex_05.Thm_PositivityTheory_Xgp_c_cov_self_x_chart_ne_zero_of_goodAt
import Theorems.hex_68.hex_8a.Thm_PositivityTheory_Xgp_c_cov_self_rho_val
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_44.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_stepCols_ne_empty
import Theorems.hex_63.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FrameChange_minor_unitCols
import Theorems.hex_10.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FrameChange_stepRows_same_side
import Theorems.hex_14.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FrameChange_unitCols_blockDiag
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_71.hex_5a.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul
import Theorems.hex_27.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_PB_UnitComb_stepCols_ne_empty
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_48.hex_65.Thm_GlobalTheory_T_block_diagonal_minor_vanishing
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
    (g₁ : M.GoodAt F₁ (mCoordIdeal zb)) (g₂ : M.GoodAt F₂ (mCoordIdeal zb)) (τ : Ψ) (i : Fin N)
    (hi : IsProperStep N j i) {I₀ I' : Finset (Fin N)} (h₀ : IsStepRows N j i I₀) (h' : IsStepRows N j i I') :
    detFac j i ((F₁.T τ)⁻¹ * F₂.T τ) * minorIJ ((F₁.T τ)⁻¹ * F₂.T τ) I₀ I' ∈ regRing M.x zb := by
  obtain ⟨k, hk⟩ : ∃ k, M.blk (τ, i) = some k :=
    Option.ne_none_iff_exists'.1 fun e => (M.blk_none _).1 e hi
  have hu₁ : IsUnit (F₁.T τ).det := (h₁.1 τ).2.isUnit
  have hS : IsBlockDiag j ((F₁.T τ)⁻¹ * F₂.T τ) := ((h₁.1 τ).1.inv hu₁).mul (h₂.1 τ).1
  set S := (F₁.T τ)⁻¹ * F₂.T τ with hSdef
  have hoff : ∀ I, ¬ IsStepRows N j i I → minorIJ S I I' = 0 := by
    intro I hI
    have hE : IsBlockDiag j (FrameChange.unitCols I' (stepCols N j i) h'.1 : Matrix (Fin N) (Fin N) M.Ω) :=
      FrameChange.unitCols_blockDiag _ _ _ (FrameChange.stepRows_same_side h')
    have := ((GlobalTheory.T.block_diagonal_minor_vanishing M.Ω N j i M.j_le).2.1 _ I (hS.mul hE) hI).resolve_right (FV.stepCols_ne_empty i)
    rw [MinorCalc.minorIJ_mul] at this
    simpa only [FrameChange.minor_unitCols, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] using this
  have e : detFac j i S * minorIJ S I₀ I' = ∑ m : ι k, F₁.u' I₀ ⟨k, m⟩ * (rho M F₁ F₂ (τ, i) * F₂.u ⟨k, m⟩ I') := by
    have r := fun m => rel h₁ h₂ (x_chart_ne_zero_of_goodAt hz g₁) hk m I' h'
    simp only [← r, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc detFac j i S * minorIJ S I₀ I'
        = ∑ I, (if I₀ = I then 1 else 0) * (detFac j i S * minorIJ S I I') := by simp
      _ = _ := Finset.sum_congr rfl fun I _ => by
          by_cases hI : IsStepRows N j i I
          · rw [← h₁.2.2.1 (τ, i) k hk I₀ I h₀ hI, Finset.sum_mul]
            exact Finset.sum_congr rfl fun m _ => by ring
          · simp only [← hSdef, hoff I hI, mul_zero, Finset.sum_const_zero]
  rw [e]
  exact Subring.sum_mem _ fun m _ => Subring.mul_mem _ (g₁.2.1 _ _).2
    (Subring.mul_mem _ (regAt_of_val (rho_val hz g₁ g₂ _)) (g₂.2.1 _ _).1)
end PositivityTheory.Xgp.c_cov_self
