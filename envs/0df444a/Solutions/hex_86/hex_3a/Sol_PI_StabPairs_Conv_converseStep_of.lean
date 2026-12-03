-- Prove2me | solution 1 for PI.StabPairs.Conv.converseStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:02:49.18736+00:00
-- url     : https://prove2.me/submissions/56cbf72f-b0c9-45e7-81a3-8d79e62a5e92

import Definitions.hex_48.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_HermBvecFvec
import Definitions.hex_be.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerPairs_ConverseStepOf
import Theorems.hex_7e.hex_28.Thm_PI_StabPairs_Conv_one_mem_UW
import Theorems.hex_1c.hex_a0.Thm_PI_StabPairsW_Fm_eq
import Theorems.hex_0f.hex_48.Thm_PI_StabPairsW_det_Zhat_ne
import Theorems.hex_4b.hex_d9.Thm_PI_StabPairsW_gramM_blocks
import Theorems.hex_94.hex_3b.Thm_PI_StabPairsW_gramM_eq
import Theorems.hex_d7.hex_0e.Thm_PI_StabPairsW_herm_GV
import Theorems.hex_49.hex_88.Thm_PI_StabPairsW_hpk_conjTranspose
import Theorems.hex_cf.hex_97.Thm_PI_StabPairsW_inv_mem_GV
import Theorems.hex_ab.hex_6e.Thm_PI_StabPairsW_isUnit_det_of_mem_GV
import Theorems.hex_f3.hex_68.Thm_PI_StabPairsW_mem_GV_iff
import Theorems.hex_74.hex_4a.Thm_PI_StabPairsW_mem_Uperp_iff
import Theorems.hex_88.hex_a1.Thm_PI_StabPairsW_mul_mem_GV
import Theorems.hex_6e.hex_61.Thm_PI_StabPairsW_uMap_eq
import Theorems.hex_19.hex_aa.Thm_PI_StabPairs_ConvAlg_rhoOf_mul
import Theorems.hex_6b.hex_d0.Thm_PI_StabPairs_ConvAlg_rhoOf_mulVec_of_ker
import Theorems.hex_24.hex_da.Thm_PI_StabPairs_ConvAlg_rhoOf_unitary
import Theorems.hex_d0.hex_f0.Thm_PI_StabPairs_Conv_N2gen
import Theorems.hex_f5.hex_39.Thm_PI_StabPairs_Conv_N3gen
import Theorems.hex_1e.hex_e1.Thm_PI_StabPairs_Conv_Z_cL
import Theorems.hex_69.hex_46.Thm_PI_StabPairs_Conv_Z_cR
import Theorems.hex_77.hex_0f.Thm_PI_StabPairs_Conv_cancel_of_pair
import Theorems.hex_f7.hex_45.Thm_PI_StabPairs_Conv_herm_bvec_fvec
import Theorems.hex_09.hex_16.Thm_PI_StabPairs_Conv_rho_eq
import Theorems.hex_e3.hex_d8.Thm_PI_StabPairs_Conv_rho_mulVec
import Theorems.hex_bc.hex_25.Thm_PI_StabPairs_Conv_ut_adiag
import Theorems.hex_93.hex_b0.Thm_PI_StabPairs_Conv_ut_sub_one_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.StabPairs PI.StabPairs.Conv
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2 PI.StabPairsW
namespace PI.StabPairs.Conv
theorem _root_.solution (hG : GramInv) : ConverseStep := by
  intro k r z z' γ hS hP p hp
  obtain ⟨u, u'⟩ := p
  obtain ⟨hu, hu', hZp⟩ := hp
  simp only at hu hu' hZp
  have hGi := hG k r z z' γ hS hP
  have hγ : γ ∈ B.GV k r := hP.1
  have hγu : IsUnit γ.det := isUnit_det_of_mem_GV hγ
  have hZ : IsUnit (Zhat k r z z' γ).det := isUnit_iff_ne_zero.mpr (det_Zhat_ne z z' hS γ hP)
  have hZh : IsUnit (Zhat k r z z' γ)ᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact hZ.star
  have hZp' : u'ᴴ * (Zhat k r z z' γ)ᴴ * u = (Zhat k r z z' γ)ᴴ := by
    have := congrArg Matrix.conjTranspose hZp
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using this
  have hGi' : IsUnit ((Fm k r z z' γ)ᴴ * Hpk k r * Fm k r z z' γ).det := by rwa [← gramM_eq]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = PI.StabPairsW.rhoOf k r z z' γ u u' := ⟨_, rfl⟩
  rw [← hρ]

  have hρF : ρ * Fm k r z z' γ = Fm k r z z' γ * Wm u u' := by
    rw [hρ, rho_eq]; exact PI.StabPairs.ConvAlg.rhoOf_mul _ _ _ hGi'
  have hcols := hρF
  rw [Fm_eq, Matrix.mul_fromCols, Wm, Matrix.fromCols_mul_fromBlocks] at hcols
  simp only [Matrix.mul_zero, add_zero, zero_add] at hcols
  obtain ⟨hA, hB⟩ := (Matrix.fromCols_ext_iff _ _ _ _).mp hcols
  have hs' : γ⁻¹ * ρ * γ * Ff k r z' = Ff k r z' * u' := by
    calc γ⁻¹ * ρ * γ * Ff k r z' = γ⁻¹ * (ρ * (γ * Ff k r z')) := by simp only [Matrix.mul_assoc]
      _ = γ⁻¹ * (γ * Ff k r z' * u') := by rw [hB]
      _ = Ff k r z' * u' := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hγu, Matrix.one_mul]

  have hWG : (Wm u u')ᴴ * ((Fm k r z z' γ)ᴴ * Hpk k r * Fm k r z z' γ) * Wm u u' =
      (Fm k r z z' γ)ᴴ * Hpk k r * Fm k r z z' γ := by
    rw [← gramM_eq, gramM_blocks z z' hS.2.1.1 hS.2.2.1 γ hγ, Wm, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [ut_adiag k r z hu, ut_adiag k r z' hu', hZp, hZp']
  have hUH : ρ ∈ B.GV k r := by
    rw [mem_GV_iff, hρ, rho_eq]
    exact PI.StabPairs.ConvAlg.rhoOf_unitary _ _ _ hpk_conjTranspose hGi' hWG
  have hexp : ∀ v, ρ *ᵥ v = v + Ff k r z *ᵥ ((u - 1) *ᵥ ((Km k r z z' γ *ᵥ v) ∘ Sum.inl)) +
      (γ * Ff k r z') *ᵥ ((u' - 1) *ᵥ ((Km k r z z' γ *ᵥ v) ∘ Sum.inr)) := by
    intro v; rw [hρ]; exact rho_mulVec k r z z' γ u u' v

  have hN : ρ ∈ Nset k r := by
    refine ⟨hUH, fun a i hi => N2gen k r z ρ hu hA a i hi, fun i j hj1 hj2 hi => ?_⟩
    refine N3gen k r z ρ i j hi ((u - 1) *ᵥ ((Km k r z z' γ *ᵥ bvec j) ∘ Sum.inl)) (ut_sub_one_last hu _) ?_
    have hc := cancel_of_pair hu hZ hZp _
      (Z_cR k r z z' γ hS hP hGi (bvec j) (fun a ha => herm_bvec_fvec k r z j hj1 hj2 a ha))
    rw [hexp, hc, Matrix.mulVec_zero, add_zero]

  have hN' : γ⁻¹ * ρ * γ ∈ Nset k r := by
    refine ⟨mul_mem_GV (mul_mem_GV (inv_mem_GV hγ) hUH) hγ, fun a i hi => N2gen k r z' _ hu' hs' a i hi,
      fun i j hj1 hj2 hi => ?_⟩
    refine N3gen k r z' _ i j hi ((u' - 1) *ᵥ ((Km k r z z' γ *ᵥ (γ *ᵥ bvec j)) ∘ Sum.inr))
      (ut_sub_one_last hu' _) ?_
    have hc := cancel_of_pair hu' hZh hZp' _
      (Z_cL k r z z' γ hS hP hGi (γ *ᵥ bvec j) (fun b hb => by
        rw [herm_GV hγ]; exact herm_bvec_fvec k r z' j hj1 hj2 b hb))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hexp, hc, Matrix.mulVec_zero, add_zero,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hγu, Matrix.one_mulVec, Matrix.one_mul]
  refine ⟨⟨⟨⟨1, one_mem_UW k r z, ρ, hN, (Matrix.one_mul ρ).symm⟩,
    γ⁻¹ * ρ * γ, ⟨1, one_mem_UW k r z', _, hN', (Matrix.one_mul _).symm⟩, ?_⟩, ?_⟩, ?_⟩
  · calc ρ = (γ * γ⁻¹) * ρ * (γ * γ⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hγu, Matrix.one_mul, Matrix.mul_one]
      _ = γ * (γ⁻¹ * ρ * γ) * γ⁻¹ := by simp only [Matrix.mul_assoc]
  · intro v hv
    rw [mem_Uperp_iff] at hv
    rw [hρ, rho_eq]
    exact PI.StabPairs.ConvAlg.rhoOf_mulVec_of_ker _ _ _ v hv
  · show (uMap k r z ρ, uMap k r z' (γ⁻¹ * ρ * γ)) = (u, u')
    rw [uMap_eq z hS.2.1 ρ u hA, uMap_eq z' hS.2.2 _ u' hs']
end PI.StabPairs.Conv
