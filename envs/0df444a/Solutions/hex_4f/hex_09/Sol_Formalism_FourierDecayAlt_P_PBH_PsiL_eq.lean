-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.PsiL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:06:29.226596+00:00
-- url     : https://prove2.me/submissions/3916c7b4-bd64-44b2-9424-5298d6945de5

import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_54.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OuterProductMatrix
import Theorems.hex_f4.hex_48.Thm_Formalism_FourierDecayAlt_P_PBH_consR_zero
import Theorems.hex_be.hex_37.Thm_Formalism_FourierDecayAlt_P_PBH_consR_succ
import Theorems.hex_51.hex_58.Thm_Formalism_FourierDecayAlt_P_PBH_dltQ_eq
import Theorems.hex_3d.hex_84.Thm_Formalism_FourierDecayAlt_P_PBH_rrQ_eq
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Dx2.Split Dx2.SplitM
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (z : U.RC k j (1 + ρ) × U.RC k 1 ρ) :
    (XC z.1 z.2, aC z.1) = tgtQ (coreQ (srcQ z)) := by
  obtain ⟨x, y⟩ := z
  have key : ∀ (r : Fin j → ℂ) (u : G.UT j → ℂ) (s : Fin j ⊕ G.UT j), combU (r, u) (eZ s) = Sum.elim r u s := by
    intro r u s
    simp only [combU]
    first
    | (rw [MeasurableEquiv.piCongrLeft_apply_apply]; cases s <;> rfl)
    | (rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]; cases s <;> rfl)
  simp only [XC, aC, tgtQ, coreQ, psiQ, phiQ, srcQ, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · funext v b
    refine Fin.cases ?_ (fun b' => ?_) b
    · simp only [combF, consR_zero, CX, Fin.cases_zero]
      try rfl
    · simp only [combF, consR_succ, CX, outerProductMatrix, Fin.cases_succ, Pi.add_apply]
      try rfl
  · funext q
    obtain ⟨s, rfl⟩ := (eZ (j := j)).surjective q
    rw [key]
    rcases s with b | p
    · change SX x y 0 b.succ = _
      simp only [Sum.elim_inl, rrQ_eq, SX, Fin.cases_zero, Fin.cases_succ]
    · change SX x y p.1.1.succ p.1.2.succ = _
      simp only [Sum.elim_inr, Pi.add_apply, dltQ_eq, SX, Fin.cases_succ]
      congr 1
      simp [U.skewOf, G.strictUpper, Matrix.conjTranspose_apply, p.2, not_lt_of_gt p.2,
        Matrix.diagonal_apply_ne _ (ne_of_lt p.2)]
  · funext a
    refine Fin.cases ?_ (fun a' => ?_) a
    · simp [SX, consR_zero]
    · simp [SX, consR_succ, U.skewOf, G.strictUpper, dltQ_eq]
  · funext c b
    simp [G.wMat, Matrix.mulVec, dotProduct]
    rfl
end Formalism.FourierDecayAlt.P.PBH
