-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.lower_left_monomial_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:20:47.224549+00:00
-- url     : https://prove2.me/submissions/583b436e-2367-47be-96c3-f388dbf2c7a7

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_6b.hex_18.Thm_Formalism_FourierDecayAlt_P_NFx4_sm_mono
import Theorems.hex_76.hex_e8.Thm_Formalism_FourierDecayAlt_P_NFx4_peel
import Theorems.hex_c4.hex_a8.Thm_Formalism_FourierDecayAlt_P_NFx4_fm_succ_j
import Theorems.hex_8d.hex_19.Thm_Formalism_FourierDecayAlt_P_NFx4_fm_succ_l
import Theorems.hex_a5.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_fm_zero
import Theorems.hex_47.hex_5e.Thm_Formalism_FourierDecayAlt_P_NFx4_diagonal_monomial_vanish
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono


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
theorem _root_.solution (j l : ℕ) :
    tL k r z z' i Y 1 0 (fun y => mono (zetaL k r z z' i g) j l (zetaL k r z z' i y) • h y) g =
      if j = 0 ∧ l = 0 then tL k r z z' i Y 1 0 h g else if j = 1 ∧ l = 0 then -tL k r z z' i Y 1 1 h g else 0 := by
  rcases j with _ | j
  · rcases l with _ | l
    · rw [fm_zero, if_pos ⟨rfl, rfl⟩]
    · rw [fm_succ_l, (peel z z' hD (smooth_mul (sm_mono z z' _ 0 l) hh) hg Y _).2.2.2.2.1, sub_self, zero_smul]
      simp
  · rw [fm_succ_j, (peel z z' hD (smooth_mul (sm_mono z z' _ j l) hh) hg Y _).1, sub_self, zero_smul, zero_sub]
    by_cases hjl : j = 0 ∧ l = 0
    · obtain ⟨rfl, rfl⟩ := hjl
      rw [fm_zero]
      simp
    · rw [diagonal_monomial_vanish z z' hD hh hg Y j l (by omega), if_neg (by omega), if_neg (by omega), neg_zero]
end Formalism.FourierDecayAlt.P.NFx4
