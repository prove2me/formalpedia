-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.K.qhtTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:09:20.93177+00:00
-- url     : https://prove2.me/submissions/ab967db0-b0eb-459e-94e9-da2e9b946413

import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
import Definitions.hex_02.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QhtTw
import Theorems.hex_c6.hex_e9.Thm_GroundTheory_Automorphic_AutomorphicForm_height_pos
import Theorems.hex_25.hex_2c.Thm_GroundTheory_Automorphic_AutomorphicForm_one_le_height
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalProjection PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.K
open scoped InnerProductSpace
namespace UpperTheory.ConvolutionTheory.K
theorem _root_.solution :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (θ : Twist μ),
      ∃ C : ℝ, ∃ c : ℕ, 0 ≤ C ∧ ∀ x : G1 K n, qht (θ.e x) ≤ C * qht x ^ c := by
  intro K _ _ n μ _ θ
  obtain ⟨C, c, h⟩ := θ.height_le
  have hb : ∀ x : G1 K n, BddBelow (Set.range fun γ : Gam K n =>
      AutomorphicForm.height (((γ : G1 K n) * x : G1 K n) : AdelicGLn.AdelicGL K n)) :=
    fun x => ⟨1, by rintro _ ⟨γ, rfl⟩; exact AutomorphicForm.one_le_height _⟩
  refine ⟨max C 0, c, le_max_right _ _, fun x => ?_⟩
  have hmono : Monotone fun t : ℝ => max C 0 * (max t 0) ^ c := fun a b hab =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hab le_rfl) c) (le_max_right _ _)
  have hcont : Continuous fun t : ℝ => max C 0 * (max t 0) ^ c := by fun_prop
  have h1 : 0 ≤ qht x := le_ciInf fun γ => (AutomorphicForm.height_pos _).le
  have := hmono.map_ciInf_of_continuousAt (hcont.continuousAt) (hb x)
  change max C 0 * (max (qht x) 0) ^ c = _ at this
  rw [max_eq_left h1] at this
  rw [this]
  refine le_ciInf fun γ => ?_
  refine (ciInf_le (hb (θ.e x)) ⟨θ.e γ, (θ.mem_gam _).2 γ.2⟩).trans ?_
  change AutomorphicForm.height ((θ.e γ * θ.e x : G1 K n) : AdelicGLn.AdelicGL K n) ≤ max C 0 * (max (AutomorphicForm.height (((γ : G1 K n) * x : G1 K n) : AdelicGLn.AdelicGL K n)) 0) ^ c
  rw [← map_mul, max_eq_left (AutomorphicForm.height_pos _).le]
  refine (h _).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (AutomorphicForm.height_pos _).le _)
end UpperTheory.ConvolutionTheory.K
