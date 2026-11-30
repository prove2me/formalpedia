-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.xPoly_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:33:14.096301+00:00
-- url     : https://prove2.me/submissions/72fc4ee3-27e1-4b5d-bfd3-ad57048c1861

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_fb.hex_3c.Thm_Formalism_FourierDecayAlt_P_NFx3_rho_sep
import Theorems.hex_e3.hex_d0.Thm_Formalism_FourierDecayAlt_P_NFx3_eval_xPoly
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution (P : M.Par) (hP : P.OK) (hTy : M.TyComplete) {ρ σ : M.Ty P} (h : xPoly P ρ = xPoly P σ) :
    ρ = σ := by
  apply (hTy P hP).2
  intro i hi
  have h0 : (xPoly P σ).eval (-(M.rho P σ i : ℂ)) = 0 := by
    rw [eval_xPoly]
    unfold M.xC
    exact Finset.prod_eq_zero hi (by ring)
  rw [← h, eval_xPoly] at h0
  unfold M.xC at h0
  obtain ⟨j, hj, hz⟩ := Finset.prod_eq_zero_iff.1 h0
  have hr : M.rho P ρ j = M.rho P σ i := by
    have : ((M.rho P ρ j : ℝ) : ℂ) = (M.rho P σ i : ℂ) := by linear_combination hz
    exact_mod_cast this
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hr (rho_sep P hP ρ σ hi hj hlt).ne
  · subst heq
    exact hr
  · exact absurd hr.symm (rho_sep P hP σ ρ hj hi hgt).ne
end Formalism.FourierDecayAlt.P.NFx3
