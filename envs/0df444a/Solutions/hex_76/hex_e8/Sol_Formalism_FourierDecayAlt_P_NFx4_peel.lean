-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.peel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:06:37.024282+00:00
-- url     : https://prove2.me/submissions/a04b5e7a-9ae5-47d2-9934-294348c107c0

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_b5.hex_ec.Thm_Formalism_FourierDecayAlt_P_NFx4_sm_star
import Theorems.hex_82.hex_9d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lin
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx2_ll_tL
import Theorems.hex_eb.hex_5f.Thm_Formalism_FourierDecayAlt_P_Qx5_zeta_comm_level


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
namespace Formalism.FourierDecayAlt.P.NFx4
theorem _root_.solution (hD : IsOpen D) {F : Mx k r → E} (hF : SmoothLev k r i D F) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D)
    (Y ζ0 : ℂ) :
    tL k r z z' i Y 1 0 (fun y => (zetaL k r z z' i y - ζ0) • F y) g =
        (zetaL k r z z' i g - ζ0) • tL k r z z' i Y 1 0 F g - tL k r z z' i Y 1 1 F g ∧
    tL k r z z' i Y 1 1 (fun y => (zetaL k r z z' i y - ζ0) • F y) g =
        (zetaL k r z z' i g - ζ0) • tL k r z z' i Y 1 1 F g ∧
    tL k r z z' i Y 0 1 (fun y => (zetaL k r z z' i y - ζ0) • F y) g =
        (zetaL k r z z' i g - ζ0) • tL k r z z' i Y 0 1 F g ∧
    tL k r z z' i Y 0 1 (fun y => (star (zetaL k r z z' i y) - star ζ0) • F y) g =
        (star (zetaL k r z z' i g) - star ζ0) • tL k r z z' i Y 0 1 F g + tL k r z z' i Y 1 1 F g ∧
    tL k r z z' i Y 1 0 (fun y => (star (zetaL k r z z' i y) - star ζ0) • F y) g =
        (star (zetaL k r z z' i g) - star ζ0) • tL k r z z' i Y 1 0 F g ∧
    tL k r z z' i Y 1 1 (fun y => (star (zetaL k r z z' i y) - star ζ0) • F y) g =
        (star (zetaL k r z z' i g) - star ζ0) • tL k r z z' i Y 1 1 F g := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := zeta_comm_level z z' hD hF hg Y
  have e1 : (fun y => (zetaL k r z z' i y - ζ0) • F y) = fun y => zetaL k r z z' i y • F y + (-ζ0) • F y :=
    funext fun y => by rw [sub_eq_add_neg, add_smul]
  have e2 : (fun y => (star (zetaL k r z z' i y) - star ζ0) • F y) =
      fun y => star (zetaL k r z z' i y) • F y + (-star ζ0) • F y :=
    funext fun y => by rw [sub_eq_add_neg, add_smul]
  have s1 := smooth_mul (sm_zeta (D := D) z z') hF
  have s2 := smooth_mul (sm_star (D := D) z z') hF
  have L := fun (p q : Fin 2) => (ll_tL (E := E) (i := i) hD z z' Y p q).lin
  rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [L 1 0 _ _ _ s1 hF g hg, c1]; module
  · rw [L 1 1 _ _ _ s1 hF g hg, c2]; module
  · rw [L 0 1 _ _ _ s1 hF g hg, c3]; module
  · rw [L 0 1 _ _ _ s2 hF g hg, c4]; module
  · rw [L 1 0 _ _ _ s2 hF g hg, c5]; module
  · rw [L 1 1 _ _ _ s2 hF g hg, c6]; module
end Formalism.FourierDecayAlt.P.NFx4
