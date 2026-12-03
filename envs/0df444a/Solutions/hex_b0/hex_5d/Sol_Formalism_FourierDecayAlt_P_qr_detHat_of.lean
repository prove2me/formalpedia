-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.qr_detHat_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:31:17.704799+00:00
-- url     : https://prove2.me/submissions/9f768ebb-6797-4f00-b328-b8a393aedec3

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Theorems.hex_33.hex_ad.Thm_Formalism_FourierDecayAlt_P_FrameEntries_capLft_smul
import Theorems.hex_4b.hex_eb.Thm_Formalism_FourierDecayAlt_P_FrameEntries_glev_inv
import Theorems.hex_20.hex_8e.Thm_Formalism_FourierDecayAlt_P_FrameEntries_herm_inv
import Theorems.hex_fe.hex_37.Thm_Formalism_FourierDecayAlt_P_FrameEntries_herm_self
import Theorems.hex_37.hex_ec.Thm_Formalism_FourierDecayAlt_P_FrameEntries_frame_inv
import Theorems.hex_55.hex_5a.Thm_Formalism_FourierDecayAlt_P_FrameEntries_uC_last
import Theorems.hex_a5.hex_85.Thm_Formalism_FourierDecayAlt_P_FrameEntries_chYY_eval
import Theorems.hex_0c.hex_9b.Thm_Formalism_FourierDecayAlt_P_FrameEntries_qhat_ring
import Theorems.hex_69.hex_2c.Thm_Formalism_FourierDecayAlt_P_FrameEntries_ring_id
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_93.hex_5b.Thm_Formalism_FourierDecayAlt_P_Qx2_herm_uh
import Theorems.hex_01.hex_33.Thm_Formalism_FourierDecayAlt_P_Qx8_fvec_last
import Theorems.hex_36.hex_d0.Thm_Formalism_FourierDecayAlt_P_Qx8_glev_inv
import Theorems.hex_d5.hex_10.Thm_Formalism_FourierDecayAlt_P_Qx8_inWb_mulVec
import Theorems.hex_e8.hex_dd.Thm_Formalism_FourierDecayAlt_P_Qx8_loc_capLft


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution (hA : Formalism.FourierDecayAlt.Qr.AlgDet) (hC : Formalism.FourierDecayAlt.Qr.ChatFrame) (hR : Formalism.FourierDecayAlt.Qr.CapRGood)
    (hS : Formalism.FourierDecayAlt.Qr.LeftRightSwap) : Formalism.FourierDecayAlt.Q.DetHat := by
  intro E _ _ k r z z' D f hz hz' hT hT' hD hf Bs Bs' hB hB' g hg Y
  have hne : herm (Hpk k r) z z ≠ 0 := by
    rw [FrameEntries.herm_self, neg_ne_zero, Complex.ofReal_ne_zero]; exact hT.ne'
  have hne' : herm (Hpk k r) z' z' ≠ 0 := by
    rw [FrameEntries.herm_self, neg_ne_zero, Complex.ofReal_ne_zero]; exact hT'.ne'
  have hgi := FrameEntries.glev_inv hg.1
  rw [FrameEntries.qhat_ring hD z z' hf Y hg, FrameEntries.ring_id hA hD z z' Y]
  obtain ⟨u, hu⟩ : ∃ u, u = uC k r (Fin.last r) Y := ⟨_, rfl⟩
  rw [← FrameEntries.uC_last, ← hu]
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = chatA (EV k r (Fin.last r) D E) u (xv k r z' (Fin.last r)) (xbv k r z' (Fin.last r))
    (mkV hD f hf) := ⟨_, rfl⟩
  have e3 : ∀ x ∈ Glev k r (Fin.last r) ∩ D, ψ.1 x = herm (Hpk k r) z' z' • capR k r Bs' u f x := by
    intro x hx
    have e4 : xv k r z' (Fin.last r) = fun j => z' (posL k r (Fin.last r) j) := by
      funext j; simp only [xv, Qx8.fvec_last]
    have e5 : xbv k r z' (Fin.last r) = fun j => herm (Hpk k r) (bvec (posL k r (Fin.last r) j)) z' := by
      funext j; simp only [xbv, Qx8.fvec_last]
    rw [hψ, e4, e5, hC E k r D hD z' Bs' hz' hne' hB' u _ x hx]
    congr 1
    exact (hR E k r k (Fin.last r) D hD Bs' hB'.1 u).loc _ _ (fun y hy => cutF_of_mem hy) x hx
  have e1 : yv k r z (Fin.last r) g = fun j => (g⁻¹ *ᵥ z) (posL k r (Fin.last r) j) := by
    funext j; simp only [yv, Qx8.fvec_last]
  have e2 : ybv k r z (Fin.last r) g = fun j => herm (Hpk k r) (bvec (posL k r (Fin.last r) j)) (g⁻¹ *ᵥ z) := by
    funext j; simp only [ybv, Qx8.fvec_last]; exact FrameEntries.herm_inv hg.1.1 _ _
  have hne2 : herm (Hpk k r) (g⁻¹ *ᵥ z) (g⁻¹ *ᵥ z) ≠ 0 := by rw [Qx2.herm_uh hgi.1]; exact hne
  show -((chYY (EV k r (Fin.last r) D E) u (yV k r z (Fin.last r) D E) (etaV k r z (Fin.last r) D E)
    (chatA (EV k r (Fin.last r) D E) u (xv k r z' (Fin.last r)) (xbv k r z' (Fin.last r)) (mkV hD f hf))).1 g) = _
  rw [← hψ, FrameEntries.chYY_eval hD z u ψ hg, e1, e2,
    hC E k r D hD (g⁻¹ *ᵥ z) _ (Qx8.inWb_mulVec hgi hz) hne2 (FrameEntries.frame_inv hg.1 hB) u ψ g hg,
    Qx2.herm_uh hgi.1, hS E k r k (Fin.last r) D hD Bs hB.1 u ψ.1 ψ.2.1 g hg,
    Qx8.loc_capLft hD Bs hB.1 u _ _ e3 g hg, FrameEntries.capLft_smul, FrameEntries.herm_self, FrameEntries.herm_self, smul_smul, ← neg_smul]
  congr 1
  push_cast
  ring
end Formalism.FourierDecayAlt.P
