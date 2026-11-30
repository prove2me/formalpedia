-- Prove2me | solution 1 for Formalism.L2.Th1.H.UnitaryConstant_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:14:26.866146+00:00
-- url     : https://prove2.me/submissions/bebfc1c0-e25a-410a-bff9-e921326d3964

import Definitions.hex_68.hex_c8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DiagIntegrable
import Definitions.hex_02.hex_0a.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_SelfDualCovolumeProof
import Theorems.hex_04.hex_af.Thm_Formalism_L2_Th1_H_SelfDualCovolume_proof
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_6f.hex_57.Thm_Formalism_L2_Th1_H_Cay_selfDual_img
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_62.hex_c0.Thm_Formalism_L2_Th1_H_UC_const_value
import Theorems.hex_93.hex_44.Thm_Formalism_L2_Th1_H_UC_sqrt_card
import Theorems.hex_6f.hex_76.Thm_Formalism_L2_Th1_H_fundamentalDomainExists
import Theorems.hex_de.hex_ad.Thm_Formalism_L2_Th1_H_indexEq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
namespace Formalism.L2.Th1.H
theorem _root_.solution : UnitaryConstant := by
  intro V _ _ _ H Λ α δ Ae hL hU hLine S hS θ hθ
  let _ : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := Measure.addHaar
  obtain ⟨D, hDf, hDb, hDpos, hsub⟩ := fundamentalDomainExists V μ Λ hL
  have hidx : relIdx (Λ ⊓ imgLat (δ : V →ₗ[ℂ] V) Λ) Λ = relIdx (imgLat (δ : V →ₗ[ℂ] V) Λ) Λ :=
    AddSubgroup.inf_relIndex_left _ _
  obtain ⟨D', hD'f, hD'b, hD'm⟩ := hsub (Λ ⊓ imgLat (δ : V →ₗ[ℂ] V) Λ) inf_le_left
    (by rw [hidx]; exact hU.idx₁)
  obtain ⟨c, hc, hval⟩ := UC.const_value μ hL hU hLine hD'f hD'b hS
  have hcov := SelfDualCovolume_proof V μ H Λ α hU.herm hU.pos hL hU.selfDual hU.semi hLine D hDf hDb
  have hcard := UC.sqrt_card hL hU hS
  have hie := indexEq V H hU.herm Λ (imgLat (δ : V →ₗ[ℂ] V) Λ) hU.selfDual
    (Cay.selfDual_img H Λ δ hU.isom hU.selfDual) hU.idx₂ hU.idx₁
  rw [hc θ hθ]
  congr 1
  rw [gaussC, hcard]
  rw [hD'm, hidx, hie, hcov] at hval
  rw [← hcov] at hval
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (relIdx (imgLat (δ : V →ₗ[ℂ] V) Λ) Λ : ℝ) := ⟨_, rfl⟩
  rw [← hn] at hval ⊢
  have hnpos : 0 < n := by
    rw [hn]
    exact_mod_cast Nat.pos_of_ne_zero hU.idx₁
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt n := ⟨_, rfl⟩
  have hspos : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hnpos
  have hss : n = s * s := by rw [hs]; exact (Real.mul_self_sqrt hnpos.le).symm
  rw [← hs] at hval ⊢
  rw [hss] at hval
  have hdt0 : LinearMap.det (Ae : V →ₗ[ℂ] V) ≠ 0 := (LinearEquiv.isUnit_det' Ae).ne_zero
  have hdn : ((‖LinearMap.det (Ae : V →ₗ[ℂ] V)‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hdt0
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
  have hDc : (((μ D).toReal : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
  push_cast at hval ⊢
  field_simp at hval ⊢
  linear_combination hval
end Formalism.L2.Th1.H
