-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.head_correspondence_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:39:15.89881+00:00
-- url     : https://prove2.me/submissions/aa372ccb-aea1-4f7e-98b4-b0fc74525695

import Definitions.hex_9c.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSettingBis
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_70.hex_f2.Thm_Formalism_FourierDecayAlt_P_exists_isotropic_frame
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Finset Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBI.HeadCorrOfParts := by
  intro hLF hVec hTy Wp Wq _ _ _ _ _ _ P p F w X μ L st Cb hD hdd hF hcut x hx
  obtain ⟨ν'r, m₀r, hLev⟩ := hLF Wp Wq P p
  set ζ := Q.zetaL P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (Fin.last _) x.2 with hζdef
  have hG : 0 < Complex.normSq ζ - Tz P.k (P.r - P.r) (p.T.bs P.r).z * Tz P.k (P.r - P.r) (p.T.bs P.r).z' :=
    hx.2.2
  have hζ : ζ ≠ 0 := by
    intro h0
    have hT := (p.T.bs P.r).T_pos
    have hT' := (p.T.bs P.r).T'_pos
    rw [h0, map_zero] at hG
    nlinarith [mul_pos hT hT']
  have hpt : D.IsLocPt [(1, ζ)] (P.r - P.r + 1) := ⟨by simp [hζ], by simp [D.ptSize]⟩
  have hptG : 0 < D.ptG (Tz P.k (P.r - P.r) (p.T.bs P.r).z * Tz P.k (P.r - P.r) (p.T.bs P.r).z') (P.r - P.r)
      [(1, ζ)] := by
    have e1 : (D.ptMatN [(1, ζ)] (P.r - P.r + 1)).det = ζ := by
      rw [show P.r - P.r + 1 = 1 by omega]
      simp [D.ptMatN, D.ptEntry, Matrix.det_unique]
    have e0 : (D.ptMatN [(1, ζ)] (P.r - P.r)).det = 1 := by
      rw [show P.r - P.r = 0 by omega]
      simp
    unfold D.ptG
    rw [e1, e0]
    simpa using hG
  obtain ⟨γ₀, hγG, hγZ, hγF⟩ := Formalism.FourierDecayAlt.P.exists_isotropic_frame P.k (P.r - P.r) Wp Wq (p.T.bs P.r) ν'r m₀r
    [(1, ζ)] hLev.2.2 hpt hptG
  have hγζ : Q.zetaL P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (Fin.last _) γ₀ = ζ := by
    have hz1 : Q.zetaL P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' (Fin.last _) γ₀ =
        Zhat P.k (P.r - P.r) (p.T.bs P.r).z (p.T.bs P.r).z' γ₀ (Fin.last _) (Fin.last _) := by
      simp only [Q.zetaL, Zhat]
    rw [hz1, hγZ]
    simp [D.ptMatN, D.ptEntry]
  obtain ⟨τ, E', hτ, hint, hidem, hsa, hex, hd, htr⟩ :=
    hTy Wp Wq P p F w X μ L st Cb ν'r m₀r hD hdd hF hcut hLev x hx γ₀ hγG hγζ hγF
  refine ⟨τ, E', hτ, hint, hidem, hsa, hex, hd, fun h hh Φ hΦ e => ?_⟩
  rw [hVec Wp Wq P p F w X μ L st Cb ν'r m₀r hD hdd hF hcut hLev x hx γ₀ hγG hγζ hγF h hh Φ hΦ e, htr]
end Formalism.FourierDecayAlt.P
