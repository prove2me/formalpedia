-- Prove2me | solution 1 for DeGiorgi.bilinFormIntegrandOfCoeff_add_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:49:52.436341+00:00
-- url     : https://prove2.me/submissions/2ea688ff-1344-4acb-aa90-753959122d19

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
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
    {Ω : Set E} {u₁ u₂ v : E → ℝ}
    (A : EllipticCoeff d Ω)
    (hu₁ : MemW1pWitness 2 u₁ Ω)
    (hu₂ : MemW1pWitness 2 u₂ Ω)
    (hv : MemW1pWitness 2 v Ω) :
    bilinFormIntegrandOfCoeff A (hu₁.add hu₂) hv =
      fun x => bilinFormIntegrandOfCoeff A hu₁ hv x + bilinFormIntegrandOfCoeff A hu₂ hv x := by
  ext x
  have hmat :
      matMulE (A.a x) ((hu₁.add hu₂).weakGrad x) =
        matMulE (A.a x) (hu₁.weakGrad x) + matMulE (A.a x) (hu₂.weakGrad x) := by
    ext i
    simp [MemW1pWitness.add, matMulE_apply, Matrix.mulVec_add, Pi.add_apply]
  simp [bilinFormIntegrandOfCoeff, hmat, inner_add_left]
end DeGiorgi
