-- Prove2me | solution 1 for Formalism.L2.G.Pend.ySub_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:50:38.955737+00:00
-- url     : https://prove2.me/submissions/018a6760-3f6e-439a-8e13-2f4745da4a8b

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Theorems.hex_d8.hex_b4.Thm_Formalism_L2_G_Pend_lamB_dyMat
import Theorems.hex_59.hex_35.Thm_Formalism_L2_G_Pend_lamB_YtMat
import Theorems.hex_36.hex_4a.Thm_Formalism_L2_G_Pend_gM_mul_hM
import Theorems.hex_83.hex_3d.Thm_Formalism_L2_G_Pend_cf_inv
import Theorems.hex_1f.hex_db.Thm_Formalism_L2_G_Pend_det_map_cD
import Theorems.hex_aa.hex_07.Thm_Formalism_L2_G_Pend_ec_ne
import Theorems.hex_84.hex_ba.Thm_Formalism_L2_G_Pend_ySub_odd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (K0 p) Kc] [Algebra X.G.Kf Kc]
  (j : ℕ) (B : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v))
namespace Formalism.L2.G.Pend
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    ((mAt X Kc j v s ((B v)⁻¹ : GL _ _)).map (cD X Kc j)) * ySub X Kc j v s =
      cD X Kc j (if IsOddPos s then (ec X Kc j B v s)⁻¹ else 1) •
        (ySub X Kc j v s).map (lamB X Kc j fun v => (B v)⁻¹) := by
  by_cases h : IsOddPos s
  · rw [if_pos h, ySub_odd X Kc j v s h]
    have h1 : (YtMat X Kc j v s).adjugate.map (lamB X Kc j fun v => (B v)⁻¹) =
        ((YtMat X Kc j v s).map (lamB X Kc j fun v => (B v)⁻¹)).adjugate :=
      RingHom.map_adjugate (lamB X Kc j (fun v => (B v)⁻¹) : DA X Kc j →+* DA X Kc j) (YtMat X Kc j v s)
    have hcf : cf X Kc j (fun v => (B v)⁻¹) v s = mAt X Kc j v s (B v) := by rw [cf_inv, if_pos h]
    have h2 : ((mAt X Kc j v s (B v)).map (cD X Kc j)).adjugate =
        cD X Kc j (ec X Kc j B v s) • (mAt X Kc j v s ((B v)⁻¹ : GL _ _)).map (cD X Kc j) := by
      have h3 : (mAt X Kc j v s (B v)).map (cD X Kc j) * (mAt X Kc j v s ((B v)⁻¹ : GL _ _)).map (cD X Kc j) = 1 := by
        rw [← Matrix.map_mul, gM_mul_hM, Matrix.map_one _ (map_zero _) (map_one _)]
      calc ((mAt X Kc j v s (B v)).map (cD X Kc j)).adjugate
          = ((mAt X Kc j v s (B v)).map (cD X Kc j)).adjugate * ((mAt X Kc j v s (B v)).map (cD X Kc j) *
              (mAt X Kc j v s ((B v)⁻¹ : GL _ _)).map (cD X Kc j)) := by rw [h3, Matrix.mul_one]
        _ = _ := by
            rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, det_map_cD]
            unfold ec
            rw [hcf]
    rw [h1, lamB_YtMat, hcf, Matrix.adjugate_mul_distrib, h2, Matrix.smul_mul, smul_smul, ← map_mul,
      inv_mul_cancel₀ (ec_ne X Kc j B v s), map_one, one_smul]
  · rw [if_neg h, map_one, one_smul]
    have h0 : ySub X Kc j v s = dyMat X Kc j v s := by unfold ySub; rw [if_neg h]
    rw [h0, lamB_dyMat, cf_inv, if_neg h, Matrix.transpose_transpose]
end Formalism.L2.G.Pend
