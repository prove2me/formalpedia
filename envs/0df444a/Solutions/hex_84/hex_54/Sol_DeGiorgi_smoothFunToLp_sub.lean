-- Prove2me | solution 1 for DeGiorgi.smoothFunToLp_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:58:20.36939+00:00
-- url     : https://prove2.me/submissions/87f912df-4bcc-4769-a98b-4768310b4b08

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Theorems.hex_d4.hex_6d.Thm_DeGiorgi_smoothFunToLp_add
import Theorems.hex_46.hex_5a.Thm_DeGiorgi_smoothFunToLp_smul
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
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
    {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v) :
    smoothFunToLp hΩ (hu.sub hv) = smoothFunToLp hΩ hu - smoothFunToLp hΩ hv := by
  have h1 : smoothFunToLp hΩ (hu.sub hv) = smoothFunToLp hΩ (hu.add (hv.smul (-1))) :=
    MemLp.toLp_congr (smoothTestWitness hΩ (hu.sub hv)).memLp
      (smoothTestWitness hΩ (hu.add (hv.smul (-1)))).memLp
      (Filter.Eventually.of_forall fun x => by ring)
  rw [h1, smoothFunToLp_add hΩ hu (hv.smul (-1)), smoothFunToLp_smul hΩ (-1) hv]
  simp [sub_eq_add_neg]
end DeGiorgi
