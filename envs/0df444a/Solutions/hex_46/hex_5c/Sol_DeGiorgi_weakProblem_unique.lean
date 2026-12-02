-- Prove2me | solution 1 for DeGiorgi.weakProblem_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:08:45.860857+00:00
-- url     : https://prove2.me/submissions/bdfb212b-ed56-4a78-b54b-28e816944e56

import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend
import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Theorems.hex_26.hex_f1.Thm_DeGiorgi_weakSolution_stability
import Theorems.hex_df.hex_6d.Thm_DeGiorgi_ae_eq_zero_of_memH01_of_gradLpOfWitness_eq_zero
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_0c.hex_f4.Thm_DeGiorgi_bilinFormOfCoeff_add_left
import Theorems.hex_c8.hex_bd.Thm_DeGiorgi_bilinFormOfCoeff_smul_left
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_c2.hex_9e.Thm_DeGiorgi_norm_gradLpOfWitness_eq
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace DeGiorgi
theorem _root_.solution
    (hd : 2 ≤ d)
    {P : WeakProblem (d := d)}
    {u v : E → ℝ}
    (hu : IsWeakSolution P u)
    (hv : IsWeakSolution P v) :
    u =ᵐ[volume.restrict P.Ω] v := by
  have hu0 : MemH01 u P.Ω := hu.left
  have hv0 : MemH01 v P.Ω := hv.left
  have hdiff0 : MemH01 (fun x => u x - v x) P.Ω := MemW01p.sub hu0 hv0
  let hwu : MemW1pWitness 2 u P.Ω :=
    DeGiorgi.MemW1p.someWitness (MemW01p.memW1p hu0)
  let hwv : MemW1pWitness 2 v P.Ω :=
    DeGiorgi.MemW1p.someWitness (MemW01p.memW1p hv0)
  let hdiff_add : MemW1pWitness 2 (fun x => u x + (-1) * v x) P.Ω :=
    hwu.add (hwv.smul (-1))
  let hdiff : MemW1pWitness 2 (fun x => u x - v x) P.Ω := {
    memLp := by
      simpa [sub_eq_add_neg, Pi.smul_apply] using hdiff_add.memLp
    weakGrad := hdiff_add.weakGrad
    weakGrad_component_memLp := by
      intro i
      simpa [sub_eq_add_neg, Pi.smul_apply] using hdiff_add.weakGrad_component_memLp i
    isWeakGrad := by
      intro i
      simpa [sub_eq_add_neg, Pi.smul_apply] using hdiff_add.isWeakGrad i }
  have hzero_test :
      ∀ (φ : E → ℝ), MemH01 φ P.Ω →
        ∀ (hφ : MemW1pWitness 2 φ P.Ω),
          bilinFormOfCoeff P.coeff hdiff hφ = 0 := by
    intro φ hφ0 hφ
    calc
      bilinFormOfCoeff P.coeff hdiff hφ
          = bilinFormOfCoeff P.coeff hdiff_add hφ := by
              rfl
      _ = bilinFormOfCoeff P.coeff hwu hφ +
            bilinFormOfCoeff P.coeff (hwv.smul (-1)) hφ := by
              simpa [hdiff_add] using bilinFormOfCoeff_add_left P.coeff hwu (hwv.smul (-1)) hφ
      _ = bilinFormOfCoeff P.coeff hwu hφ + (-1) * bilinFormOfCoeff P.coeff hwv hφ := by
            rw [bilinFormOfCoeff_smul_left (-1) P.coeff hwv hφ]
      _ = P.rhs φ + (-1) * P.rhs φ := by rw [hu.right hwu φ hφ0 hφ, hv.right hwv φ hφ0 hφ]
      _ = 0 := by ring
  have h_ws : bilinFormOfCoeff P.coeff hdiff hdiff = (0 : ℝ) := hzero_test _ hdiff0 hdiff
  have hstab :
      (∫ x, ‖hdiff.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict P.Ω)) ^ (1 / (2 : ℝ)) ≤
        P.coeff.lam⁻¹ * (0 : ℝ) := by
    simpa using weakSolution_stability P.coeff hdiff0 hdiff
      (rhs := fun _ : E → ℝ => (0 : ℝ)) (C_F := 0) (by norm_num)
      (by intro φ hφ0 hφ; simp) h_ws
  have hseminorm_zero :
      (∫ x, ‖hdiff.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict P.Ω)) ^ (1 / (2 : ℝ)) = 0 := by
    refine le_antisymm ?_ ?_
    · simpa using hstab
    · positivity
  have hgrad_zero : gradLpOfWitness hdiff = 0 := by
    apply norm_eq_zero.mp
    simpa [norm_gradLpOfWitness_eq hdiff] using hseminorm_zero
  have hdiff_ae_zero :
      (fun x => u x - v x) =ᵐ[volume.restrict P.Ω] 0 := by
    exact ae_eq_zero_of_memH01_of_gradLpOfWitness_eq_zero hd P.hΩ P.hΩ_bdd hdiff0 hdiff hgrad_zero
  filter_upwards [hdiff_ae_zero] with x hx
  simpa [sub_eq_zero] using hx
end DeGiorgi
