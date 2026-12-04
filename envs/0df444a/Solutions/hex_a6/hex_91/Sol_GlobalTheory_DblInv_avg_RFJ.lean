-- Prove2me | solution 1 for GlobalTheory.DblInv.avg_RFJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:13.794754+00:00
-- url     : https://prove2.me/submissions/b57c1fda-a424-4152-b57b-796454d974c4

import Mathlib
import Definitions.hex_22.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ToOneSucc
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricPositionsDoubleIntegralExistsUnique
import Definitions.hex_9e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiTargetBilinearFormIntegral
import Definitions.hex_74.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatSelfAverageHeisenberg
import Definitions.hex_ce.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemFourierJacobiSubgroupIffParabolicMulColumn
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_61.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAvgForm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ca.hex_58.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FourierJacobiAverage_app_coe
import Theorems.hex_b5.hex_34.Thm_GlobalTheory_PosOneIntegral_omRight_apply
import Theorems.hex_41.hex_e8.Thm_GlobalTheory_RootEx_ConjVol_colE_add
import Theorems.hex_fb.hex_9d.Thm_GlobalTheory_RootEx_ExchangeSupport_colE_add
import Theorems.hex_fc.hex_5c.Thm_GlobalTheory_RootEx_Exchange_colE_mul_embX
import Theorems.hex_d7.hex_91.Thm_GlobalTheory_RootEx_FourierJacobiGroup_colE_add
import Theorems.hex_1c.hex_21.Thm_GlobalTheory_RootEx_FourierJacobiGroup_mem_RFJ_iff
import Theorems.hex_3e.hex_3d.Thm_GlobalTheory_RootEx_OpELevi_nabs_pos
import Theorems.hex_75.hex_f4.Thm_GlobalTheory_RootEx_Radical_exists_of_mem_R
import Theorems.hex_9d.hex_f7.Thm_GlobalTheory_RootEx_Unfolding_omR_mul
import Theorems.hex_3b.hex_78.Thm_GlobalTheory_RootEx_Unfolding_omR_smooth
import Theorems.hex_24.hex_ba.Thm_GlobalTheory_RootEx_Unfolding_omR_val
import Theorems.hex_0a.hex_9a.Thm_GlobalTheory_RootEx_Unfolding_orbit_locallyConstant
import Theorems.hex_30.hex_ef.Thm_GlobalTheory_RootEx_VolN_exists_of_mem_R
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_SplitWeil_Model_nabs_pos
import Theorems.hex_66.hex_39.Thm_GlobalTheory_SplitWeil_integral_comp_mulVec_eq_smul
import Theorems.hex_b1.hex_39.Thm_GlobalTheory_SplitWeil_nabs_pos
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.PosOneIntegral.omRight_apply



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.PosOne
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ IsFJ Represents RFJ app_coe)
open GlobalTheory.RootEx.Unfolding (omR omR_val omR_mul omR_smooth orbit_locallyConstant opL)
noncomputable section
open GlobalTheory GlobalTheory.DblInv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {c : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
namespace GlobalTheory.DblInv
theorem _root_.solution {ρ : ℕ} (h1 : 1 ≤ ρ) (h2 : ρ < c) (ν : Measure k) [ν.IsAddHaarMeasure] (t : GL (n ⊕ Fin c) k → ℂ)
    (ht : ∀ (x : GL n k), ∀ u ∈ N k n c (ρ + 1), ∀ h, t (embX c x * u * h) =
      (((nabs k (Matrix.GeneralLinearGroup.det x))⁻¹ : ℝ) : ℂ) * t h)
    {r : GL (n ⊕ Fin c) k} (hr : r ∈ RFJ k n c ρ) (h : GL (n ⊕ Fin c) k) :
    ∫ β : n → k, t (colE c (ρ + 1) β * (r * h)) ∂(Measure.pi fun _ => ν) =
      ∫ β : n → k, t (colE c (ρ + 1) β * h) ∂(Measure.pi fun _ => ν) := by
  have := secondCountable k
  obtain ⟨H1, H2⟩ := FourierJacobiGroup.mem_RFJ_iff k n c ρ h1 h2
  obtain ⟨r₁, hr₁, β₀, rfl⟩ := (H1 r).1 hr
  obtain ⟨x, u, hu, rfl⟩ := Radical.exists_of_mem_R hr₁
  have e : ∀ β : n → k, t (colE c (ρ + 1) β * (embX c x * u * colE c (ρ + 1) β₀ * h)) =
      (((nabs k (Matrix.GeneralLinearGroup.det x))⁻¹ : ℝ) : ℂ) *
        (fun γ => t (colE c (ρ + 1) (γ + β₀) * h)) ((x⁻¹).val.mulVec β) := by
    intro β
    rw [← ht x _ (H2 ((x⁻¹).val.mulVec β) u hu), ← FourierJacobiGroup.colE_add]
    congr 1
    simp only [← mul_assoc]
    rw [Exchange.colE_mul_embX]
    group
  simp only [e]
  rw [integral_const_mul, integral_comp_mulVec_eq_smul ν x⁻¹ (fun γ => t (colE c (ρ + 1) (γ + β₀) * h)),
    integral_add_right_eq_self (fun γ => t (colE c (ρ + 1) γ * h)) β₀, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul]
  have e2 : nabs k (Matrix.GeneralLinearGroup.det x⁻¹) = (nabs k (Matrix.GeneralLinearGroup.det x))⁻¹ := by
    simp [nabs]
  rw [e2, inv_inv, inv_mul_cancel₀ (nabs_pos _ _).ne']
  simp
end GlobalTheory.DblInv
