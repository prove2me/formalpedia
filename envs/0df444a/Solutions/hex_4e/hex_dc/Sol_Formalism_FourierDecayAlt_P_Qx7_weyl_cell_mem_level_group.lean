-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.weyl_cell_mem_level_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:29:20.79528+00:00
-- url     : https://prove2.me/submissions/0983adea-47e4-43fc-9326-31d4271160f5

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_35.hex_17.Thm_Formalism_FourierDecayAlt_P_Qx7_Hh
import Theorems.hex_e2.hex_1d.Thm_Formalism_FourierDecayAlt_P_Qx7_h_e_e
import Theorems.hex_9b.hex_29.Thm_Formalism_FourierDecayAlt_P_Qx7_h_es_es
import Theorems.hex_41.hex_cd.Thm_Formalism_FourierDecayAlt_P_Qx7_h_e_es
import Theorems.hex_a7.hex_b5.Thm_Formalism_FourierDecayAlt_P_Qx7_h_es_e
import Theorems.hex_9d.hex_a5.Thm_Formalism_FourierDecayAlt_P_Qx7_weyl_cell_mulVec
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_70.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_add_left
import Theorems.hex_86.hex_82.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_add_right
import Theorems.hex_ff.hex_8b.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_conj
import Theorems.hex_68.hex_b3.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_smul_left
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_62.hex_1d.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_add_left
import Theorems.hex_03.hex_ee.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_add_right
import Theorems.hex_67.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_left
import Theorems.hex_88.hex_d6.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_right
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_f7.hex_fb.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_add_left
import Theorems.hex_92.hex_34.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_add_right
import Theorems.hex_cc.hex_bf.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_conj
import Theorems.hex_0c.hex_1c.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_smul_left
import Theorems.hex_b5.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_smul_right
import Theorems.hex_e2.hex_69.Thm_Formalism_FourierDecayAlt_P_B2x8_mem_UH_of
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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



set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped ComplexConjugate
variable {k r : ℕ}
local notation "⟪" u ", " v "⟫" => herm (Hpk k r) u v
variable {l : Fin r}
local notation "𝐞" => bvec (eI k r l)
local notation "𝐬" => bvec (esI k r l)
namespace Formalism.FourierDecayAlt.P.Qx7
theorem _root_.solution {c : ℂ} (hc : c ≠ 0) : w1 k r l c ∈ Glev k r l.castSucc := by
  have hc' : conj c ≠ 0 := (map_ne_zero _).2 hc
  refine ⟨?_, fun a ha => ?_⟩
  · apply B2x8.mem_UH_of
    intro u w
    have h1 : ⟪𝐞, w⟫ = conj ⟪w, 𝐞⟫ := (B2x8.herm_conj _ Hh _ _).symm
    have h2 : ⟪𝐬, w⟫ = conj ⟪w, 𝐬⟫ := (B2x8.herm_conj _ Hh _ _).symm
    rw [weyl_cell_mulVec, weyl_cell_mulVec]
    simp only [B2x8.herm_add_left, B2x8.herm_add_right, B2x8.herm_smul_left, B2x8.herm_smul_right, h_e_e, h_es_es,
      h_e_es, h_es_e, if_true, h1, h2, map_sub, map_mul, map_inv₀, Complex.conj_conj]
    field_simp
    ring
  · have hne : a ≠ l := fun h' => by
      rw [h', Fin.val_castSucc] at ha; exact lt_irrefl l.val ha
    constructor
    · rw [weyl_cell_mulVec, h_e_e, h_e_es, if_neg hne]; simp
    · rw [weyl_cell_mulVec, h_es_e, h_es_es, if_neg hne]; simp
end Formalism.FourierDecayAlt.P.Qx7
