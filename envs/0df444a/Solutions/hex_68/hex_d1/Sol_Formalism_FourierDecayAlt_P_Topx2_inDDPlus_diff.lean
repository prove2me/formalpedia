-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx2.inDDPlus_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:28:31.85355+00:00
-- url     : https://prove2.me/submissions/d973d689-0083-4b95-a0c1-d80b49502bf8

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_1e.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishingAtRelevantPoints
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_5f.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetClassEstimate
import Definitions.hex_e5.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FibreExpansionZeroFails
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Theorems.hex_1f.hex_c5.Thm_Formalism_FourierDecayAlt_P_Topx2_ckOn_neg
import Theorems.hex_7c.hex_9d.Thm_Formalism_FourierDecayAlt_P_Topx2_opApply_diffOp
import Theorems.hex_a7.hex_28.Thm_Formalism_FourierDecayAlt_P_Topx2_opOrder_diffOp
import Theorems.hex_a6.hex_b9.Thm_Formalism_FourierDecayAlt_P_Topx2_rho_sub
import Theorems.hex_a3.hex_10.Thm_Formalism_FourierDecayAlt_P_Topx2_epart_left
import Theorems.hex_0a.hex_28.Thm_Formalism_FourierDecayAlt_P_Topx2_epart_right
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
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
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.Topx2
theorem _root_.solution (D : B.RealPlaceData k r Wp Wq) {nf nf' : ℕ} {fib : Fin nf → B.Mat k r → C6.EndH Wp Wq}
    {fib' : Fin nf' → B.Mat k r → C6.EndH Wp Wq} {L : Finset (Fin (r + 2))} {o κ o' κ' : ℕ}
    {Θ₁ Θ₂ : B.DiffOp k r Wp Wq} (h₁ : C6.InDDPlus D fib L o κ Θ₁) (h₂ : C6.InDDPlus D fib' L o' κ' Θ₂) :
    C6.InDDPlus D (Fin.append fib fib') L (max o o') (max κ κ') (diffOp Θ₁ Θ₂) := by
  unfold C6.InDDPlus at h₁ h₂ ⊢
  obtain ⟨hs₁, hc₁, ht₁⟩ := h₁
  obtain ⟨hs₂, hc₂, ht₂⟩ := h₂
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    rcases List.mem_append.1 hT with hT | hT
    · exact hs₁ T hT
    · obtain ⟨T₂, hT₂, rfl⟩ := List.mem_map.1 hT
      exact ⟨ckOn_neg (hs₂ T₂ hT₂).1, ckOn_neg (hs₂ T₂ hT₂).2⟩
  · intro p hp f hf g hg
    have mono : ∀ (m m' : ℕ∞), m' ≤ m → B.CkOn m (B.GV k r) f → B.CkOn m' (B.GV k r) f := by
      intro m m' hm h g₀ hg₀
      obtain ⟨U, f', hU, hgU, hcd, heq⟩ := h g₀ hg₀
      exact ⟨U, f', hU, hgU, hcd.of_le (by exact_mod_cast hm), heq⟩
    rw [opOrder_diffOp] at hf
    have e1 := hc₁ p hp f (mono _ _ (by exact_mod_cast le_max_left _ _) hf) g hg
    have e2 := hc₂ p hp f (mono _ _ (by exact_mod_cast le_max_right _ _) hf) g hg
    have hfun : B.opApply (diffOp Θ₁ Θ₂) f = fun x => B.opApply Θ₁ f x - B.opApply Θ₂ f x := by
      funext x
      exact opApply_diffOp Θ₁ Θ₂ f x
    rw [opApply_diffOp, e1, e2, hfun, rho_sub]
  · intro T hT
    rcases List.mem_append.1 hT with hT | hT
    · obtain ⟨P, a, b, c, es, hP, hab, hlen, hlie, hco⟩ := ht₁ T hT
      refine ⟨P, a, b, c, es.map fun e => (Fin.castAdd nf' e.1, e.2), ?_, hab, ?_, ?_, ?_⟩
      · obtain ⟨q, hq, hqe⟩ := hP
        exact ⟨q, hq.trans (le_max_left _ _), hqe⟩
      · simp only [List.map_map, Function.comp_def]
        exact hlen.trans (le_max_left _ _)
      · intro e he X hX
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        exact hlie e' he' X hX
      · intro g hg
        rw [hco g hg, epart_left]
    · obtain ⟨T₂, hT₂, rfl⟩ := List.mem_map.1 hT
      obtain ⟨P, a, b, c, es, hP, hab, hlen, hlie, hco⟩ := ht₂ T₂ hT₂
      refine ⟨fun g => -P g, a, b, c, es.map fun e => (Fin.natAdd nf e.1, e.2), ?_, hab, ?_, ?_, ?_⟩
      · obtain ⟨q, hq, hqe⟩ := hP
        refine ⟨-q, ?_, fun g => ?_⟩
        · rw [MvPolynomial.totalDegree_neg]
          exact hq.trans (le_max_right _ _)
        · rw [map_neg, ← hqe g]
      · simp only [List.map_map, Function.comp_def]
        exact hlen.trans (le_max_right _ _)
      · intro e he X hX
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
        exact hlie e' he' X hX
      · intro g hg
        show -T₂.coef g = _
        rw [hco g hg, epart_right]
        simp [neg_mul, neg_smul]
end Formalism.FourierDecayAlt.P.Topx2
