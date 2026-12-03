-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.diagonal_monomial_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:42.687307+00:00
-- url     : https://prove2.me/submissions/b0569023-e786-43a9-a97c-a3b455a08a7a

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_6b.hex_18.Thm_Formalism_FourierDecayAlt_P_NFx4_sm_mono
import Theorems.hex_76.hex_e8.Thm_Formalism_FourierDecayAlt_P_NFx4_peel
import Theorems.hex_c4.hex_a8.Thm_Formalism_FourierDecayAlt_P_NFx4_fm_succ_j
import Theorems.hex_8d.hex_19.Thm_Formalism_FourierDecayAlt_P_NFx4_fm_succ_l
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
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
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.Qx5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
  (z z' : Fin (2 * r + k + 1) → ℂ)
variable (hD : IsOpen D) {h : Mx k r → E} (hh : SmoothLev k r i D h) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) (Y : ℂ)
include hD hh hg
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (j l : ℕ) (hjl : j + l ≠ 0) :
    tL k r z z' i Y 1 1 (fun y => mono (zetaL k r z z' i g) j l (zetaL k r z z' i y) • h y) g = 0 := by
  rcases j with _ | j
  · rcases l with _ | l
    · simp at hjl
    · rw [fm_succ_l, (peel z z' hD (smooth_mul (sm_mono z z' _ 0 l) hh) hg Y _).2.2.2.2.2, sub_self, zero_smul]
  · rw [fm_succ_j, (peel z z' hD (smooth_mul (sm_mono z z' _ j l) hh) hg Y _).2.1, sub_self, zero_smul]
end Formalism.FourierDecayAlt.P.NFx4
