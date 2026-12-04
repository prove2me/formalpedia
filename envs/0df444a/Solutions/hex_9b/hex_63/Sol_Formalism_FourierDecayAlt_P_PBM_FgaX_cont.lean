-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.FgaX_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:37:52.11213+00:00
-- url     : https://prove2.me/submissions/889417f0-c5a4-41aa-ba95-fcfc12fa2d87

import Definitions.hex_3e.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiCStarMul
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Definitions.hex_07.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChiLIntegrable
import Theorems.hex_c4.hex_93.Thm_Formalism_FourierDecayAlt_P_PBM_gaX_cont
import Theorems.hex_c9.hex_a0.Thm_Formalism_FourierDecayAlt_P_PBM_gaXi_mem_GV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (σ : Equiv.Perm (Fin r)) (d : Fin r → ℂ)
    (hd : ∀ i, d i ≠ 0) (F : B.Mat k r → E) (hFc : ContinuousOn F (B.GV k r)) (γ : B.Mat k 0) (hγ : γ ∈ B.GV k 0) :
    Continuous fun ξ : U.Xi k r 0 0 σ => F (gaX σ d γ ξ) := by
  have hm : ∀ ξ : U.Xi k r 0 0 σ, gaX σ d γ ξ ∈ B.GV k (r + 0 + 0) := fun ξ => gaXi_mem_GV σ d hd ξ γ hγ
  have h := ContinuousOn.comp_continuous (f := gaX σ d γ) (s := B.GV k (r + 0 + 0)) hFc (gaX_cont σ d hd γ) hm
  exact h
end Formalism.FourierDecayAlt.P.PBM
