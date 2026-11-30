-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.FV.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:02:32.522028+00:00
-- url     : https://prove2.me/submissions/348cf18e-f1c2-46b7-9c4a-ec7f4971efc2

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_df.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsBlkCover
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_71.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeScalarFactorStatement
import Definitions.hex_86.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FrameChangeUnderFieldMap
import Theorems.hex_ae.hex_9b.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_isStepRows_stepCols
import Theorems.hex_aa.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_sum_minor_mul
import Theorems.hex_51.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_coef_ne_zero
import Theorems.hex_39.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_map_inv_eq
import Theorems.hex_41.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_map_rel
import Theorems.hex_6c.hex_d7.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_reg_values
import Theorems.hex_25.hex_83.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_valAt_one__e77723554f03
import Theorems.hex_a3.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_valMat_one
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_FV_valMat_blockDiag
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_69.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_regMat_mul
import Theorems.hex_cd.hex_b6.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_reg_mul
import Theorems.hex_47.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_reg_sum
import Theorems.hex_80.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_inv
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_5e.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_ValRing_regAt_mul
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_b7.hex_ec.Thm_GlobalTheory_T_frame_change_scalar_factor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.FV
namespace GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.FV
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (K₂ : Type) [Fintype K₂] (ι₂ : K₂ → Type) [∀ k, Fintype (ι₂ k)] (Ω₂ : Type) [Field Ω₂] (x₂ : (Σ k, ι₂ k) → Ω₂) (φ : M.Ω →+* Ω₂) (zb : (Σ k, ι₂ k) → ℂ) (F₁ F₂ : FrameData ι Ψ N M.Ω M.blk), zb ∈ mcPts (mCoordIdeal x₂) → M.IsFrame F₁ → M.IsFrame F₂ → (∀ k, M.x ⟨k, F₁.c k⟩ ≠ 0) → (∀ k, M.x ⟨k, F₂.c k⟩ ≠ 0) → ∀ (p : Ψ × Fin N) (k : K), M.blk p = some k → (∀ (m : ι k) (I : Finset (Fin N)), RegAt x₂ (mCoordIdeal zb) (φ (F₁.u ⟨k, m⟩ I)) ∧ RegAt x₂ (mCoordIdeal zb) (φ (F₂.u ⟨k, m⟩ I)) ∧ RegAt x₂ (mCoordIdeal zb) (φ (F₁.u' I ⟨k, m⟩)) ∧ RegAt x₂ (mCoordIdeal zb) (φ (F₂.u' I ⟨k, m⟩))) → (∀ a b, RegAt x₂ (mCoordIdeal zb) ((((F₁.T p.1).map φ)⁻¹ * (F₂.T p.1).map φ) a b) ∧ RegAt x₂ (mCoordIdeal zb) ((((F₂.T p.1).map φ)⁻¹ * (F₁.T p.1).map φ) a b)) → ∃ c : ℂ, c ≠ 0 ∧ ∀ h : Matrix (Fin N) (Fin N) ℂ, IsBlockDiag j h → ∀ m : ι k, ∑ I, valAt x₂ (φ (F₁.u ⟨k, m⟩ I)) zb * minorIJ (CovMap.LocImg.valMat x₂ zb (((F₁.T p.1).map φ)⁻¹ * (F₂.T p.1).map φ) * h) I (stepCols N j p.2) = c * ∑ I, valAt x₂ (φ (F₂.u ⟨k, m⟩ I)) zb * minorIJ h I (stepCols N j p.2) := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M K₂ _ ι₂ _ Ω₂ _ x₂ φ zb F₁ F₂ hz hF₁ hF₂ hc₁ hc₂ p k hp hu hS
  obtain ⟨ρ, -, hρ⟩ := GlobalTheory.T.frame_change_scalar_factor K ι Φ y Ψ N j M F₁ F₂ hF₁ hF₂ hc₁ hc₂ p k hp
  have hd₁ := (hF₁.1 p.1).2
  have hd₂ := (hF₂.1 p.1).2
  have hstep : IsStepRows N j p.2 (stepCols N j p.2) := isStepRows_stepCols p.2
  have hinv : ∀ F : FrameData ι Ψ N M.Ω M.blk, M.IsFrame F →
      ∑ m : ι k, φ (F.u' (stepCols N j p.2) ⟨k, m⟩) * φ (F.u ⟨k, m⟩ (stepCols N j p.2)) = 1 := fun F hF => by
    have e := hF.2.2.1 p k hp _ _ hstep hstep
    rw [if_pos rfl] at e
    rw [← map_one φ, ← e, map_sum]
    exact Finset.sum_congr rfl fun m _ => (map_mul φ _ _).symm
  have hrel := map_rel φ (fun (m : ι k) I => F₁.u ⟨k, m⟩ I) (fun (m : ι k) I => F₂.u ⟨k, m⟩ I) _ _ hd₁ ρ
    (IsStepRows N j p.2) hρ
  obtain ⟨hr, hval⟩ := reg_values hz p.2 (fun (m : ι k) I => φ (F₁.u ⟨k, m⟩ I))
    (fun (m : ι k) I => φ (F₂.u ⟨k, m⟩ I)) (fun m : ι k => φ (F₂.u' (stepCols N j p.2) ⟨k, m⟩)) _ (φ ρ) _ hstep
    (fun m I => (hu m I).1) (fun m I => (hu m I).2.1) (fun m => (hu m _).2.2.2) (fun a b => (hS a b).1) hrel
    (hinv F₂ hF₂)
  refine ⟨valAt x₂ (φ ρ) zb, ?_, fun h hh m => sum_minor_mul M.j_le p.2 _ _ _ _ hval h hh m⟩
  have hu₂ : IsUnit (F₂.T p.1).det := isUnit_iff_ne_zero.2 hd₂
  have hu₁ : IsUnit (F₁.T p.1).det := isUnit_iff_ne_zero.2 hd₁
  have e21 : ((F₂.T p.1).map φ)⁻¹ * (F₁.T p.1).map φ = ((F₂.T p.1)⁻¹ * F₁.T p.1).map φ := by
    rw [Matrix.map_mul, map_inv_eq φ _ hd₂]
  have e12 : ((F₁.T p.1).map φ)⁻¹ * (F₂.T p.1).map φ = ((F₁.T p.1)⁻¹ * F₂.T p.1).map φ := by
    rw [Matrix.map_mul, map_inv_eq φ _ hd₁]
  have hprod : (((F₁.T p.1).map φ)⁻¹ * (F₂.T p.1).map φ) * (((F₂.T p.1).map φ)⁻¹ * (F₁.T p.1).map φ) = 1 := by
    rw [e12, e21, ← Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu₂,
      Matrix.nonsing_inv_mul _ hu₁]
    exact Matrix.map_one _ (map_zero φ) (map_one φ)
  have hbd : IsBlockDiag j (((F₂.T p.1).map φ)⁻¹ * (F₁.T p.1).map φ) := by
    rw [e21]
    exact ((((hF₂.1 p.1).1.inv hu₂).mul (hF₁.1 p.1).1).map φ)
  have hSS := (regMat_mul hz (fun a b => (hS a b).1) (fun a b => (hS a b).2)).2
  rw [hprod, valMat_one hz] at hSS
  refine coef_ne_zero M.j_le p.2 _ _ (fun m : ι k => valAt x₂ (φ (F₁.u' (stepCols N j p.2) ⟨k, m⟩)) zb) _ _ _ hval
    (valMat_blockDiag hz hbd) hSS.symm ?_
  have e := (reg_sum hz Finset.univ
    (fun m : ι k => φ (F₁.u' (stepCols N j p.2) ⟨k, m⟩) * φ (F₁.u ⟨k, m⟩ (stepCols N j p.2)))
    fun m _ => ValRing.regAt_mul (hu m _).2.2.1 (hu m _).1).2
  rw [hinv F₁ hF₁, valAt_one' hz] at e
  rw [e]
  exact Finset.sum_congr rfl fun m _ => (reg_mul hz (hu m _).2.2.1 (hu m _).1).2.symm
end GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg.FV
