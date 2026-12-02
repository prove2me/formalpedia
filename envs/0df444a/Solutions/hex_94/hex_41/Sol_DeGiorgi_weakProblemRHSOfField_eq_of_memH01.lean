-- Prove2me | solution 1 for DeGiorgi.weakProblemRHSOfField_eq_of_memH01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:51:23.898562+00:00
-- url     : https://prove2.me/submissions/ceed691a-fdd9-43f5-b9c0-b032092477f7

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_58.hex_c3.Thm_DeGiorgi_HasWeakPartialDeriv_ae_eq
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_d3.hex_7e.Thm_DeGiorgi_MemW1pWitness_ae_eq
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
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
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω) {F : E → E} {v : E → ℝ}
    (hv0 : MemH01 v Ω) (hv : MemW1pWitness 2 v Ω) :
    weakProblemRHSOfField (Ω := Ω) F v = divergenceRHSOfField F hv := by
  let _ := (inferInstance : NeZero d)
  rw [weakProblemRHSOfField, dif_pos hv0]
  let hw0 : MemW1pWitness 2 v Ω :=
    DeGiorgi.MemW1p.someWitness (MemW01p.memW1p hv0)
  have hgrad_ae : hw0.weakGrad =ᵐ[volume.restrict Ω] hv.weakGrad := by
    have hp2 : (1 : ENNReal) ≤ 2 := by
      norm_num
    have hcomp :
        ∀ i : Fin d,
          (fun x => hw0.weakGrad x i) =ᵐ[volume.restrict Ω] (fun x => hv.weakGrad x i) := by
      intro i
      exact HasWeakPartialDeriv.ae_eq hΩ (hw0.isWeakGrad i) (hv.isWeakGrad i)
        ((hw0.weakGrad_component_memLp i).locallyIntegrable hp2)
        ((hv.weakGrad_component_memLp i).locallyIntegrable hp2)
    filter_upwards [ae_all_iff.2 hcomp] with x hx
    ext i
    exact hx i
  have hintegral :
      ∫ x in Ω, divergenceRHSIntegrandOfField F hw0 x =
        ∫ x in Ω, divergenceRHSIntegrandOfField F hv x := by
    apply integral_congr_ae
    filter_upwards [hgrad_ae] with x hx
    simpa [divergenceRHSIntegrandOfField, hw0] using
      congrArg (fun g => ⟪F x, g⟫_ℝ) hx
  simpa [hw0, divergenceRHSOfField] using congrArg Neg.neg hintegral
end DeGiorgi
