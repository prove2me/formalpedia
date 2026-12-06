-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.rdV_torus
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:28:46.850416+00:00
-- url     : https://prove2.me/submissions/67ad4dd8-7c27-4e7a-b186-b89f185c801f

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
import Theorems.hex_82.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutHL_hM_inLie
import Theorems.hex_b2.hex_95.Thm_Formalism_FourierDecayAlt_P_CutHL_hasFDerivAt_x0_in_tau
import Theorems.hex_07.hex_d2.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_x0_GV
import Theorems.hex_fc.hex_cf.Thm_Formalism_FourierDecayAlt_P_Qx2_hasDeriv_ext
import Theorems.hex_2c.hex_91.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_glev0
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ}
theorem solution (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (hj : j + 1 ≤ r) (Dm : Set (Q.Mx k r))
    (Ψ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))
    (hS : Q.SmoothLev k r 0 Dm Ψ) (hZ : Z.det ≠ 0) (hτ : τ ≠ 0) (hγ : γ ∈ B.GV k (r - (j + 1)))
    (hx : x0 k r j hj Z τ γ ∈ Dm) (s : ℂ) :
    RdV (hM k r j hj (Fin.last j) (Fin.last j) s) Ψ (x0 k r j hj Z τ γ) =
      fderiv ℝ (fun τ' => Ψ (x0 k r j hj Z τ' γ)) τ (s * τ) := by
  have hxG : x0 k r j hj Z τ γ ∈ Q.Glev k r 0 := SingleEntryHermitianProducts.glev0 (x0_GV hj hZ hτ hγ)
  obtain ⟨U, F, hU, hxU, hF, hFU⟩ := hS _ ⟨hxG, hx⟩
  have hd : DifferentiableAt ℝ F (x0 k r j hj Z τ γ) :=
    (hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)
  have hrd := (Formalism.FourierDecayAlt.P.Qx2.hasDeriv_ext hU hxU hxG (hM_inLie hj s) hd hFU).deriv
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_x0_in_tau hj hZ hτ γ s
  have hcomp : HasFDerivAt (fun τ' => F (x0 k r j hj Z τ' γ)) ((fderiv ℝ F (x0 k r j hj Z τ γ)).comp L) τ :=
    hd.hasFDerivAt.comp τ hL
  have hev : (fun τ' => Ψ (x0 k r j hj Z τ' γ)) =ᶠ[𝓝 τ] fun τ' => F (x0 k r j hj Z τ' γ) := by
    have hmem : ∀ᶠ τ' in 𝓝 τ, x0 k r j hj Z τ' γ ∈ U := hL.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)
    filter_upwards [hmem, isOpen_ne.mem_nhds hτ] with τ' h1 h2
    exact hFU _ h1 (SingleEntryHermitianProducts.glev0 (x0_GV hj hZ h2 hγ))
  unfold RdV
  rw [hrd, (hcomp.congr_of_eventuallyEq hev).fderiv, ContinuousLinearMap.comp_apply, hLv]
