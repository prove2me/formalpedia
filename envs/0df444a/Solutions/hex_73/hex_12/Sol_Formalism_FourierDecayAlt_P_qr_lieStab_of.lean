-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.qr_lieStab_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:33:28.985756+00:00
-- url     : https://prove2.me/submissions/04385769-4a59-424a-96c1-2235136d7a58

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_b3.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFrameTwo
import Theorems.hex_2d.hex_28.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_exp_mem
import Theorems.hex_7e.hex_54.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_uw_mul
import Theorems.hex_5a.hex_63.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_dOp_stab
import Theorems.hex_25.hex_8d.Thm_Formalism_FourierDecayAlt_P_B5_exp_mem
import Theorems.hex_e2.hex_9e.Thm_Formalism_FourierDecayAlt_P_QrD_exp_uw
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_82.hex_f3.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uw_mul
import Theorems.hex_69.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_self__1fb92c1e2c1d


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
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Qr.ExpGen → Formalism.FourierDecayAlt.Qr.PiExp → Formalism.FourierDecayAlt.Qr.EcLie → Formalism.FourierDecayAlt.Qr.LieStab := by
  intro hG hP hE W _ _ _ k r z π Bs hz hT hπ hB S hS h hh
  have hzz : herm (Hpk k r) z z ≠ 0 := by
    rw [Qx8.herm_self']
    intro h0
    rw [neg_eq_zero, Complex.ofReal_eq_zero] at h0
    exact hT.ne' h0
  refine (hG k r z hz hT (fun h => h ∈ UWset k r z ∧ ∀ v ∈ S, π h v ∈ S) ⟨Qx8.uw_one z, fun v hv => ?_⟩ ?_ h hh).2
  · rw [hπ.1.1]
    exact hv
  · intro X g hX hg
    have h1 : NormedSpace.exp X ∈ UWset k r z := by
      have := exp_uw hX 1
      simpa using this
    have h2 : π (NormedSpace.exp X) = NormedSpace.exp (dOp π X) := by
      have := hP W k r z π hπ X hX 1
      simpa using this
    refine ⟨SkewHermitianParts.uw_mul h1 hg.1, fun v hv => ?_⟩
    rw [hπ.1.2 _ h1 _ hg.1, h2]
    exact SkewHermitianParts.exp_mem S (SkewHermitianParts.dOp_stab hE hz hzz hπ hB hS hX) _ (hg.2 v hv)
end Formalism.FourierDecayAlt.P
