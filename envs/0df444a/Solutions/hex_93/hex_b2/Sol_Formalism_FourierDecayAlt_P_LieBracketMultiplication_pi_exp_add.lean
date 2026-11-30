-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LieBracketMultiplication.pi_exp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:28:48.291527+00:00
-- url     : https://prove2.me/submissions/f3575b43-5c68-4ca4-bc2d-20df6a75aab1

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ba.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftDerivativeCurves
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Theorems.hex_4d.hex_c6.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_mul
import Theorems.hex_27.hex_7f.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_uw_pow
import Theorems.hex_79.hex_41.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_pi_pow
import Theorems.hex_fd.hex_82.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_dOp_smul
import Theorems.hex_e2.hex_9e.Thm_Formalism_FourierDecayAlt_P_QrD_exp_uw
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_82.hex_f3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.LieBracketMultiplication
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}
namespace Formalism.FourierDecayAlt.P.LieBracketMultiplication
theorem _root_.solution (hT : Qr.Trotter) (hM : Qr.TrotterMx) (hP : Qr.PiExp) (hπ : Qr.IsRepW k r z π) {X Y : Mx k r}
    (hX : InLieW k r z X) (hY : InLieW k r z Y) (t : ℝ) :
    π (NormedSpace.exp ((t : ℂ) • (X + Y))) = NormedSpace.exp (t • (dOp π X + dOp π Y)) := by
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  have hX' := lie_smul hX t
  have hY' := lie_smul hY t
  have h1 := hM _ ((t : ℂ) • X) ((t : ℂ) • Y)
  rw [← smul_add] at h1
  have hmem : ∀ n : ℕ, (NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • ((t : ℂ) • X)) *
      NormedSpace.exp ((((n : ℝ)⁻¹ : ℝ) : ℂ) • ((t : ℂ) • Y))) ^ n ∈ UWset k r z :=
    fun n => uw_pow (uw_mul (exp_uw hX' _) (exp_uw hY' _)) n
  have hlim := exp_uw (lie_add hX hY) t
  have h2 := (hπ.2 _ hlim).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall hmem⟩)
  have h3 := hT (W →L[ℂ] W) (t • dOp π X) (t • dOp π Y)
  rw [← smul_add] at h3
  refine tendsto_nhds_unique h2 (h3.congr fun n => ?_)
  simp only [Function.comp]
  rw [pi_pow hπ.1 (uw_mul (exp_uw hX' _) (exp_uw hY' _)) n, hπ.1.2 _ (exp_uw hX' _) _ (exp_uw hY' _),
    hP W k r z π hπ _ hX', hP W k r z π hπ _ hY', dOp_smul hπ hX, dOp_smul hπ hY]
  rfl
end Formalism.FourierDecayAlt.P.LieBracketMultiplication
