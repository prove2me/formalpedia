-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.type_projectors_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:45:40.433994+00:00
-- url     : https://prove2.me/submissions/0cc1a1a8-c2e5-4156-85c3-75caa7f294da

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_7a.hex_0a.Thm_Formalism_FourierDecayAlt_P_Topx1_typ_EB_adj
import Theorems.hex_04.hex_ff.Thm_Formalism_FourierDecayAlt_P_Topx1_typ_proj_orth
import Theorems.hex_a6.hex_e3.Thm_Formalism_FourierDecayAlt_P_Topx1_typ_capSp_orth
import Theorems.hex_02.hex_aa.Thm_Formalism_FourierDecayAlt_P_Topx1_typ_frame_exists
import Theorems.hex_9d.hex_09.Thm_Formalism_FourierDecayAlt_P_Topx1_typ_frame_change
import Theorems.hex_18.hex_6d.Thm_Formalism_FourierDecayAlt_P_Topx1_typ_xC
import Theorems.hex_0b.hex_8d.Thm_Formalism_FourierDecayAlt_P_Topx1_typ_poly_ne
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_a6.hex_55.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_frame_sub
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_a8.hex_27.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_sub
import Theorems.hex_b0.hex_ef.Thm_Formalism_FourierDecayAlt_P_frame_general_linear
import Theorems.hex_1b.hex_82.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_frame_sub
import Theorems.hex_c2.hex_a2.Thm_Formalism_FourierDecayAlt_Qr_mem_CapSp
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
noncomputable section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.Topx1
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Top.TypeProjExists := by
  intro Wp Wq _ _ _ _ _ _ P z z' π π' e hPl he hez hee
  obtain ⟨hOK, hz, -, hTz, -, hT, -⟩ := hPl
  obtain ⟨-, hrep, hcont, hunit, -, -⟩ := hT
  have hTpos : 0 < Tz P.k P.r z := hTz ▸ hOK.T_pos
  obtain ⟨Bs₀, hB₀⟩ := typ_frame_exists P.k P.r hOK.k_pos z e hz hTpos he hez hee
  have hB₀' := HermitianFormSums.frame_sub hB₀
  obtain ⟨hGl, hcap⟩ := frame_general_linear Wp P.k P.r (P.k - 1) z π Bs₀ ⟨hrep, hcont⟩ hB₀'
  have hadj := typ_EB_adj hrep hcont hunit hB₀'
  let J : M.Ty P → Submodule ℂ Wp := fun ρ => Qr.CapSp (Qr.EB π Bs₀) (typM P ρ)
  have hch : ∀ Bs, IsFrameOf P.k P.r [z, e] Bs → ∀ w v, capRep P.k P.r π Bs w v = capRep P.k P.r π Bs₀ w v :=
    fun Bs hB w v => typ_frame_change P.k P.r hOK.k_pos z e π Bs Bs₀ hz hTpos he hez hee ⟨hrep, hcont⟩ hB hB₀ w v
  have hJ : ∀ ρ v, v ∈ J ρ ↔ ∀ w, capRep P.k P.r π Bs₀ w v = M.xC P ρ (w - ((P.k : ℂ) - 2) / 2) • v := by
    intro ρ v
    rw [Qr.mem_CapSp]
    refine forall_congr' fun w => ?_
    rw [hcap w v, typ_xC]
  have horth : ∀ ρ ρ', ρ ≠ ρ' → ∀ v ∈ J ρ, v ∈ (J ρ')ᗮ := fun ρ ρ' h v hv =>
    typ_capSp_orth (Qr.EB π Bs₀) hGl hadj _ _ (typ_poly_ne P hOK ρ ρ' h) hv
  refine ⟨{ E := fun ρ => (J ρ).starProjection, idem := ?_, orth := ?_, selfAdj := ?_, eigen := ?_, full := ?_ }⟩
  · intro ρ
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    exact Submodule.starProjection_eq_self_iff.mpr ((J ρ).starProjection_apply_mem v)
  · intro ρ ρ' h
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
    exact typ_proj_orth _ (horth ρ' ρ (Ne.symm h) _ ((J ρ').starProjection_apply_mem v))
  · intro ρ v v'
    exact Submodule.inner_starProjection_left_eq_right _ v v'
  · intro Bs hB ρ w v
    rw [hch Bs hB]
    exact (hJ ρ _).1 ((J ρ).starProjection_apply_mem v) w
  · intro Bs hB ρ v hv
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [hJ]
    intro w
    rw [← hch Bs hB]
    exact hv w
end Formalism.FourierDecayAlt.P
