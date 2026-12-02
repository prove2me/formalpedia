-- Prove2me | solution 1 for DeGiorgi.smoothGradToLp_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:58:45.3301+00:00
-- url     : https://prove2.me/submissions/654f6d3f-1c9b-422c-b559-662ffd847ef4

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Theorems.hex_4a.hex_fa.Thm_DeGiorgi_smoothGradToLp_add
import Theorems.hex_bb.hex_14.Thm_DeGiorgi_smoothGradToLp_smul
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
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
    smoothGradToLp hΩ (hu.sub hv) = smoothGradToLp hΩ hu - smoothGradToLp hΩ hv := by
  calc
    smoothGradToLp hΩ (hu.sub hv)
        = smoothGradToLp hΩ hu + smoothGradToLp hΩ (hv.smul (-1)) := by
            simpa [IsSmoothTestOn.sub] using smoothGradToLp_add hΩ hu (hv.smul (-1))
    _ = smoothGradToLp hΩ hu - smoothGradToLp hΩ hv := by
          rw [smoothGradToLp_smul hΩ (-1) hv]
          simp [sub_eq_add_neg]
end DeGiorgi
