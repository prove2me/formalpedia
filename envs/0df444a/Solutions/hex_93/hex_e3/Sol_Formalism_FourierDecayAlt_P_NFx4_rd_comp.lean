-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.rd_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:08.907649+00:00
-- url     : https://prove2.me/submissions/d02e0b18-a6c7-4a62-b331-6a5fcd9e3fa1

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_b4.hex_50.Thm_Formalism_FourierDecayAlt_P_B5_curve_zero
import Theorems.hex_49.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx2_rd_hasDeriv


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
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
  {U : Set ℂ} (z z' : Fin (2 * r + k + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (hU : IsOpen U) (hDU : ∀ g ∈ D, zetaL k r z z' i g ∈ U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {g X : Mx k r} (hg : g ∈ Glev k r i ∩ D) (hX : inLieLev k r i X) :
    RdV X (fun y => f (zetaL k r z z' i y)) g = fderiv ℝ f (zetaL k r z z' i g) (RdV X (zetaL k r z z' i) g) := by
  have h1 := rd_hasDeriv (sm_zeta (D := D) z z') hg hX
  have hfd : HasFDerivAt f (fderiv ℝ f (zetaL k r z z' i g)) (zetaL k r z z' i g) :=
    ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hDU g hg.2))).hasFDerivAt
  have h2 := hfd.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [B5.curve_zero])
  exact h2.deriv
end Formalism.FourierDecayAlt.P.NFx4
