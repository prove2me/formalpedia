-- Prove2me | solution 1 for GlobalTheory.interior_word_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:57:55.327053+00:00
-- url     : https://prove2.me/submissions/51ea5244-8664-4178-8944-e24f2a389cf8

import Mathlib
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_81.hex_56.Def_GroundTheory_AutomorphicForms_HarishChandraInvariance_Compact
import Definitions.hex_47.hex_d4.Def_GroundTheory_AutomorphicForms_DixmierMalliavin
import Definitions.hex_16.hex_b9.Def_GroundTheory_AutomorphicForms_GKModules_ParametricIntegral
import Definitions.hex_d8.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZeroMemSolSet
import Definitions.hex_b2.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInvariantVectorFieldsExpCoordsSmoothFrameStatement
import Definitions.hex_95.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticWeakSolWordDerivLeConstMulSupStatement
import Definitions.hex_2e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEllipticWeakSolOfPolynomialLaplacianZeroStatement
import Definitions.hex_b0.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightDerivWordExpCoordsDifferentialOperatorStatement
import Definitions.hex_f4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInteriorEstimateDerivWordPolyLaplacian
import Theorems.hex_3c.hex_69.Thm_GlobalTheory_foldr_rightDeriv_leftTranslate
import Theorems.hex_3f.hex_7f.Thm_GlobalTheory_T_elliptic_weakSol_wordDeriv_le_const_mul_sup
import Theorems.hex_4b.hex_12.Thm_GlobalTheory_T_exists_elliptic_weakSol_of_polynomial_laplacian_zero
import Theorems.hex_1d.hex_78.Thm_GlobalTheory_T_leftInvariantVectorFields_expCoords_smooth_frame
import Theorems.hex_9a.hex_d3.Thm_GlobalTheory_T_rightDerivWord_expCoords_differentialOperator
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_81.hex_df.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_contDiff_comp_coordEquiv
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_79.hex_6f.Thm_GroundTheory_Automorphic_conjCME_apply
import Theorems.hex_48.hex_09.Thm_GroundTheory_Automorphic_coordEquiv_zero
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.conjCME_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic
open scoped ContDiff Manifold
open GlobalTheory
open ZetaZeros.D.EllReg GlobalTheory.HCA
namespace GlobalTheory
theorem _root_.solution : ∀ (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (G : Subgroup 𝔸ˣ) (𝔤 : Submodule ℝ 𝔸) (h : IsExpLieAlgebra G 𝔤) (d : ℕ) (b : Module.Basis (Fin d) ℝ 𝔤) (P : Polynomial ℂ), P.Monic → ∃ Kc : Set G, IsCompact Kc ∧ ∀ l : List 𝔤, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : h.smoothFuns (F := ℂ), Polynomial.aeval (∑ i, h.rightDerivEnd (F := ℂ) (b i) * h.rightDerivEnd (F := ℂ) (b i)) P f = 0 → ∀ (g : G) (M : ℝ), (∀ y ∈ Kc, ‖(f : G → ℂ) (g * y)‖ ≤ M) → ‖l.foldr h.rightDeriv (f : G → ℂ) g‖ ≤ C * M := by
  intro 𝔸 _ _ _ _ G 𝔤 h d b P hP
  obtain ⟨r₁, hr₁, m, a, ha, hell, hsol⟩ := GlobalTheory.T.exists_elliptic_weakSol_of_polynomial_laplacian_zero 𝔸 G 𝔤 h d b P hP
  obtain ⟨r₂, hr₂, c, hc⟩ := GlobalTheory.T.leftInvariantVectorFields_expCoords_smooth_frame 𝔸 G 𝔤 h d b
  refine ⟨(fun x : E d => h.expG (coordEquiv b x)) '' Metric.closedBall 0 r₁,
    (isCompact_closedBall 0 r₁).image (h.continuous_expG.comp (coordEquiv b).continuous), ?_⟩
  intro l
  obtain ⟨al, -, hword⟩ := GlobalTheory.T.rightDerivWord_expCoords_differentialOperator 𝔸 G 𝔤 h d b r₂ c hc l
  have hsup : ∀ w : List (Fin d), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E d → ℂ, ContinuousOn u (Metric.ball 0 r₁) →
      WeakSol (oneSys m a) (Metric.ball 0 r₁) u → ∀ M : ℝ, (∀ x ∈ Metric.ball (0 : E d) r₁, ‖u x‖ ≤ M) →
      ‖dw w u 0‖ ≤ C * M := fun w =>
    GlobalTheory.T.elliptic_weakSol_wordDeriv_le_const_mul_sup d Unit (oneSys m a) (Metric.ball 0 r₁) Metric.isOpen_ball (fun _ n w => ha n w)
      (fun x hx ξ hξ => ⟨(), hell x hx ξ hξ⟩) w 0 (Metric.mem_ball_self hr₁)
  choose Cw hCw0 hCw using hsup
  refine ⟨∑ n ∈ Finset.range (l.length + 1), ∑ w : Fin n → Fin d, ‖al n w 0‖ * Cw (List.ofFn w),
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun w _ => mul_nonneg (norm_nonneg _) (hCw0 _), ?_⟩
  intro f hf g M hM
  have hfs : h.IsSmoothFun (f : G → ℂ) := f.2
  have hf' : h.IsSmoothFun (fun y : G => (f : G → ℂ) (g * y)) := by
    letI := h.chartedSpace
    haveI := h.lieGroup ∞
    exact ContMDiff.comp (I' := 𝓘(ℝ, 𝔤)) hfs (contMDiff_const.mul contMDiff_id)
  have key : l.foldr h.rightDeriv (f : G → ℂ) g =
      apOp l.length al (fun y => (f : G → ℂ) (g * h.expG (coordEquiv b y))) 0 := by
    have := hword _ hf' 0 (Metric.mem_ball_self hr₂)
    rw [foldr_rightDeriv_leftTranslate] at this
    simpa [coordEquiv_zero] using this
  have hu : ContinuousOn (fun y => (f : G → ℂ) (g * h.expG (coordEquiv b y))) (Metric.ball 0 r₁) :=
    (h.contDiff_comp_coordEquiv hfs g b).continuous.continuousOn
  have hbd : ∀ x ∈ Metric.ball (0 : E d) r₁, ‖(f : G → ℂ) (g * h.expG (coordEquiv b x))‖ ≤ M :=
    fun x hx => hM _ ⟨x, Metric.ball_subset_closedBall hx, rfl⟩
  have hdw : ∀ w : List (Fin d),
      ‖dw w (fun y => (f : G → ℂ) (g * h.expG (coordEquiv b y))) 0‖ ≤ Cw w * M :=
    fun w => hCw w _ hu (hsol f hf g) M hbd
  rw [key, apOp]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hdw _) (norm_nonneg _)
end GlobalTheory
