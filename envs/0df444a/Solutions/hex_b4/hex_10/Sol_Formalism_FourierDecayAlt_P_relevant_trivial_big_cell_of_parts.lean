-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.relevant_trivial_big_cell_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:22:16.469313+00:00
-- url     : https://prove2.me/submissions/26cd36d8-3f17-4aee-87df-2191a404911c

import Definitions.hex_aa.hex_60.Def_Formalism_HermitianCurvature_LemmaDensOfSteps
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnitriangularEqOneOfMinorsNonzero
import Theorems.hex_0a.hex_5c.Thm_Formalism_FourierDecayAlt_P_unitriangular_eq_one_of_minors_nonzero
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_3a.hex_95.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_G
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Formalism.DoubleCosetMeasures (IsUpUni IsLowUni isUpUni_mul isLowUni_mul isLowUni_det)
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.DensityAveraging.RTrivBigOfParts := by
  intro h2 h3 k r Wp Wq _ _ _ _ _ D γ hγ hrel
  have hStd : C2.Std k r D.z D.z' := ⟨D.k_pos, ⟨D.z_mem, D.T_pos⟩, ⟨D.z'_mem, D.T'_pos⟩⟩
  have hPos : C2.PosPt k r D.z D.z' γ := ⟨hγ.1, hγ.2.1⟩
  have hγu : IsUnit γ.det := Dx2.OrbJ.isUnit_of_G hγ.1
  obtain ⟨_, hReq, _, _, _⟩ := h2 k r D.z D.z' γ hStd hPos
  obtain ⟨hbij, hinj, _⟩ := h3 k r D.z D.z' γ hStd hPos
  have hN1 : (1 : B.Mat k r) ∈ Nset k r := (unipotent_radical_closed k r).one_mem
  have hconj : ∀ ρ : B.Mat k r, γ * (γ⁻¹ * ρ * γ) * γ⁻¹ = ρ := by
    intro ρ
    simp [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hγu, Matrix.mul_nonsing_inv_cancel_left _ _ hγu]
  have mem : ∀ ρ ∈ Rset γ, ρ ∈ C2.Rst k r D.z D.z' γ := by
    intro ρ hρ
    rw [hReq]
    exact ⟨hρ.1, γ⁻¹ * ρ * γ, hρ.2, (hconj ρ).symm⟩
  have one_R : (1 : B.Mat k r) ∈ Rset γ := ⟨hN1, by simpa [Matrix.nonsing_inv_mul _ hγu] using hN1⟩
  have hZ : ∀ (l : ℕ) (hl : l ≤ r + 1),
      ((Zhat k r D.z D.z' γ).submatrix (Fin.castLE hl) (Fin.castLE hl)).det ≠ 0 :=
    fun l hl => hγ.2.2 ⟨l, by omega⟩ (Finset.mem_univ _)
  have huOne : ∀ x ∈ C2.Rst k r D.z D.z' γ, C2.uMap k r D.z x = 1 := by
    intro x hx
    obtain ⟨h1, h2', h3'⟩ := hbij.mapsTo hx
    exact unitriangular_eq_one_of_minors_nonzero h1 h2' h3' hZ
  ext ρ
  constructor
  · intro hρ
    exact hinj (mem ρ hρ) (mem 1 one_R) ((huOne ρ (mem ρ hρ)).trans (huOne 1 (mem 1 one_R)).symm)
  · intro hρ
    rw [Set.mem_singleton_iff.mp hρ]
    exact one_R
end Formalism.FourierDecayAlt.P
