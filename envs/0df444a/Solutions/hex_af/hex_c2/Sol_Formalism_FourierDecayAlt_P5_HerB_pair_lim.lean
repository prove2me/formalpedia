-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.pair_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:51:05.165504+00:00
-- url     : https://prove2.me/submissions/153e4d4e-e9f9-4be6-b9f8-c8c86084244a

import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Definitions.hex_ab.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntUv
import Theorems.hex_1f.hex_2c.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_add_left
import Theorems.hex_7d.hex_e7.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_add_right
import Theorems.hex_d0.hex_26.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_smul_left
import Theorems.hex_71.hex_d7.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_smul_right
import Theorems.hex_60.hex_e1.Thm_Formalism_FourierDecayAlt_P5_HerB_tendsto_int_uv
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_1b.hex_b2.Thm_Formalism_FourierDecayAlt_P_B5_hs_add_left
import Theorems.hex_15.hex_b3.Thm_Formalism_FourierDecayAlt_P_B5_hs_add_right
import Theorems.hex_70.hex_d4.Thm_Formalism_FourierDecayAlt_P_B5_hs_smul_right
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_c8.hex_9c.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_mul
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_42.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx5_Rep_mul
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_3b.hex_f0.Thm_Formalism_FourierDecayAlt_P_Qx7_LD_mul
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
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
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (φ ψ aφ bφ a'ψ b'ψ : α → (Wq →L[ℂ] Wp)) (F D D' : ℕ → α → ℂ) (M : ℝ)
    (hFm : ∀ n, AEStronglyMeasurable (F n) μ) (hDm : ∀ n, AEStronglyMeasurable (D n) μ)
    (hD'm : ∀ n, AEStronglyMeasurable (D' n) μ)
    (hF : ∀ n x, ‖F n x‖ ≤ 1) (hD : ∀ n x, ‖D n x‖ ≤ M) (hD' : ∀ n x, ‖D' n x‖ ≤ M)
    (hl : ∀ x, ∀ᶠ n in atTop, F n x = 1 ∧ D n x = 0 ∧ D' n x = 0)
    (h1 : Integrable (fun x => B.hsInner (aφ x) (ψ x)) μ) (h2 : Integrable (fun x => B.hsInner (φ x) (a'ψ x)) μ)
    (h3 : Integrable (fun x => B.hsInner (bφ x) (ψ x)) μ) (h4 : Integrable (fun x => B.hsInner (φ x) (b'ψ x)) μ)
    (heq : ∀ n, ∫ x, B.hsInner (F n x • aφ x + D n x • bφ x) (F n x • ψ x) ∂μ =
      ∫ x, B.hsInner (F n x • φ x) (F n x • a'ψ x + D' n x • b'ψ x) ∂μ) :
    ∫ x, B.hsInner (aφ x) (ψ x) ∂μ = ∫ x, B.hsInner (φ x) (a'ψ x) ∂μ := by
  have hcF : ∀ n, AEStronglyMeasurable (fun x => conj (F n x)) μ := fun n =>
    Complex.continuous_conj.comp_aestronglyMeasurable (hFm n)
  have hcD' : ∀ n, AEStronglyMeasurable (fun x => conj (D' n x)) μ := fun n =>
    Complex.continuous_conj.comp_aestronglyMeasurable (hD'm n)
  have hL : Tendsto (fun n => ∫ x, B.hsInner (F n x • aφ x + D n x • bφ x) (F n x • ψ x) ∂μ) atTop
      (𝓝 (∫ x, B.hsInner (aφ x) (ψ x) ∂μ)) := by
    refine (tendsto_int_uv (fun x => B.hsInner (aφ x) (ψ x)) (fun x => B.hsInner (bφ x) (ψ x)) h1 h3
      (fun n x => F n x * conj (F n x)) (fun n x => D n x * conj (F n x)) M
      (fun n => (hFm n).mul (hcF n)) (fun n => (hDm n).mul (hcF n)) ?_ ?_ ?_).congr fun n => ?_
    · intro n x
      rw [norm_mul, Complex.norm_conj]
      nlinarith [hF n x, norm_nonneg (F n x)]
    · intro n x
      rw [norm_mul, Complex.norm_conj]
      nlinarith [hF n x, hD n x, norm_nonneg (F n x), norm_nonneg (D n x)]
    · intro x
      filter_upwards [hl x] with n hn
      rw [hn.1, hn.2.1]
      simp
    · congr 1
      funext x
      simp only [hs_smul_right, hs_add_left, hs_smul_left]
      ring
  have hR : Tendsto (fun n => ∫ x, B.hsInner (F n x • φ x) (F n x • a'ψ x + D' n x • b'ψ x) ∂μ) atTop
      (𝓝 (∫ x, B.hsInner (φ x) (a'ψ x) ∂μ)) := by
    refine (tendsto_int_uv (fun x => B.hsInner (φ x) (a'ψ x)) (fun x => B.hsInner (φ x) (b'ψ x)) h2 h4
      (fun n x => F n x * conj (F n x)) (fun n x => F n x * conj (D' n x)) M
      (fun n => (hFm n).mul (hcF n)) (fun n => (hFm n).mul (hcD' n)) ?_ ?_ ?_).congr fun n => ?_
    · intro n x
      rw [norm_mul, Complex.norm_conj]
      nlinarith [hF n x, norm_nonneg (F n x)]
    · intro n x
      rw [norm_mul, Complex.norm_conj]
      nlinarith [hF n x, hD' n x, norm_nonneg (F n x), norm_nonneg (D' n x)]
    · intro x
      filter_upwards [hl x] with n hn
      rw [hn.1, hn.2.2]
      simp
    · congr 1
      funext x
      simp only [hs_add_right, hs_smul_right, hs_smul_left]
      ring
  exact tendsto_nhds_unique (hL.congr heq) hR
end Formalism.FourierDecayAlt.P5.HerB
