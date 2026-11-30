-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.W4.gens_Zc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:38:40.301774+00:00
-- url     : https://prove2.me/submissions/00e9fffa-27b0-4b24-a923-45f1b72cef9f

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Definitions.hex_5c.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairOperatorCommute
import Definitions.hex_ef.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMatrixTransferConjTransposeCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Theorems.hex_35.hex_db.Thm_Formalism_FourierDecayAlt_P_TLA_W4_mem_Zc
import Theorems.hex_57.hex_37.Thm_Formalism_FourierDecayAlt_P5_HerA_c_fns
import Theorems.hex_ad.hex_cd.Thm_Formalism_FourierDecayAlt_P5_HerA_cb_fns
import Theorems.hex_60.hex_d2.Thm_Formalism_FourierDecayAlt_P5_HerA_cbi_fns
import Theorems.hex_a6.hex_ef.Thm_Formalism_FourierDecayAlt_P5_HerA_ci_fns
import Theorems.hex_d9.hex_88.Thm_Formalism_FourierDecayAlt_P5_HerA_fn_comm6
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.W4
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.Fr4
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.W4
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : AHyp L st) : P5.HerA.Gens (Zc L) L st := by
  have fz : ∀ g ∈ zfns L, g ∈ L.fns := by
    intro g hg
    simp only [zfns, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [LevelData.fns]
  have hz : ∀ g ∈ zfns L, ∀ x ∈ siteOps L, Commute x g := by
    intro g hg x hx
    have hgf := fz g hg
    simp only [siteOps, Set.mem_union, Set.mem_range] at hx
    simp only [zfns, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hx with ((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [L.p_ζ l, L.p_ζi l, L.p_ζb l, L.p_ζbi l, L.p_GG l, L.p_GGi l]
    · rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [L.pb_ζ l, L.pb_ζi l, L.pb_ζb l, L.pb_ζbi l, L.pb_GG l, L.pb_GGi l]
    · exact P5.HerA.fn_comm6 L (P5.HerA.c_fns L l) hgf
    · exact P5.HerA.fn_comm6 L (P5.HerA.ci_fns L l) hgf
    · exact P5.HerA.fn_comm6 L (P5.HerA.cb_fns L l) hgf
    · exact P5.HerA.fn_comm6 L (P5.HerA.cbi_fns L l) hgf
  have hx : ∀ Y, ∀ g ∈ siteOps L, Commute g (st.x Y) := by
    intro Y g hg
    have e : st.x Y = L.GGi * st.QQ Y 1 1 := by rw [h.start.tau, ← mul_assoc, L.GGi_GG, one_mul]
    rw [e]
    exact (hz _ (by simp [zfns]) g hg).mul_right (h.qq_site Y 1 1 g hg).symm
  refine ⟨fun g hg => mem_Zc h (hz g hg), fun Y _ i j => mem_Zc h fun g hg => (h.qq_site Y i j g hg).symm,
    fun Y _ => mem_Zc h (hx Y), fun Y hY _ => mem_Zc h fun g hg => ?_⟩
  obtain ⟨u, v⟩ := h.start.x_xi Y hY
  have hg' := (hx Y g hg).eq
  show g * st.xi Y = st.xi Y * g
  calc g * st.xi Y = st.xi Y * st.x Y * g * st.xi Y := by rw [v, one_mul]
    _ = st.xi Y * (g * st.x Y) * st.xi Y := by rw [hg']; simp only [mul_assoc]
    _ = st.xi Y * g := by rw [mul_assoc, mul_assoc, u, mul_one]
end Formalism.FourierDecayAlt.P.TLA.W4
