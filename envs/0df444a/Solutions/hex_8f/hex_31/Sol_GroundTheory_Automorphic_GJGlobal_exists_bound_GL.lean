-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.exists_bound_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:41:31.693536+00:00
-- url     : https://prove2.me/submissions/513265b9-719b-4108-bb55-7e868540c33c

import Mathlib
import Definitions.hex_97.hex_f7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalTheta
import Definitions.hex_be.hex_d8.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalBound
import Theorems.hex_6c.hex_57.Thm_GroundTheory_Automorphic_GJGlobal_tsum_norm_GL_le
import Theorems.hex_ee.hex_a2.Thm_GroundTheory_Automorphic_GJGlobal_rpow_le_of_one_lt
import Theorems.hex_45.hex_5e.Thm_GroundTheory_Automorphic_GJGlobal_coe_mul_diagonal_mul
import Theorems.hex_68.hex_b7.Thm_GroundTheory_Automorphic_GJGlobal_exists_bound_tsum
import Theorems.hex_ea.hex_8b.Thm_GroundTheory_Automorphic_GJGlobal_exists_decay_tsum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (hn0 : 0 < n) {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) {φ₁ φ₂ : AdelicGLn.AdelicGL K n → ℂ}
    (h₁ : φ₁ ∈ cuspForms K n) (h₂ : φ₂ ∈ cuspForms K n) (N : ℝ) :
    ∃ C M D : ℝ, ∀ (t : {r : ℝ // 0 < r}) (x y : normOneGL K n),
      Summable (fun γ : GL (Fin n) K => ‖Φ ((centralSection K n t * (x : AdelicGLn.AdelicGL K n)⁻¹ *
        AdelicGLn.diagonal K n γ * (y : AdelicGLn.AdelicGL K n) : AdelicGLn.AdelicGL K n) :
          Matrix (Fin n) (Fin n) 𝔸[K])‖) ∧
      ‖φ₂ (x : AdelicGLn.AdelicGL K n)‖ * ‖φ₁ (y : AdelicGLn.AdelicGL K n)‖ *
        ∑' γ : GL (Fin n) K, ‖Φ ((centralSection K n t * (x : AdelicGLn.AdelicGL K n)⁻¹ *
          AdelicGLn.diagonal K n γ * (y : AdelicGLn.AdelicGL K n) : AdelicGLn.AdelicGL K n) :
            Matrix (Fin n) (Fin n) 𝔸[K])‖ ≤
        (if (t : ℝ) < 1 then C * (t : ℝ) ^ (-max M 0) else D * (t : ℝ) ^ (-N)) := by
  obtain ⟨C₁, M₁, hC₁0, hC₁⟩ := exists_bound_tsum hΦ h₁ h₂
  obtain ⟨D, -, hD⟩ := exists_decay_tsum hn0 hΦ h₁ h₂ N
  refine ⟨C₁, M₁, D, fun t x y => ?_⟩
  obtain ⟨hs, hb⟩ := hC₁ x x.2 y y.2 t
  have hGL := tsum_norm_GL_le _ _ hs
  have e : ∀ γ : GL (Fin n) K, ‖Φ ((centralSection K n t * (x : AdelicGLn.AdelicGL K n)⁻¹ *
      AdelicGLn.diagonal K n γ * (y : AdelicGLn.AdelicGL K n) : AdelicGLn.AdelicGL K n) :
        Matrix (Fin n) (Fin n) 𝔸[K])‖ =
      ‖Φ (((centralSection K n t * (x : AdelicGLn.AdelicGL K n)⁻¹ : AdelicGLn.AdelicGL K n) :
        Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat (γ : Matrix (Fin n) (Fin n) K) *
          ((y : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]))‖ := fun γ => by
    rw [coe_mul_diagonal_mul]
  simp_rw [e]
  refine ⟨hGL.1, ?_⟩
  split_ifs with ht
  · have ht0 : (0 : ℝ) < t := t.2
    have h1 : 1 ≤ (t : ℝ)⁻¹ := (one_le_inv₀ ht0).2 ht.le
    have hmax : max 1 (t : ℝ)⁻¹ = (t : ℝ)⁻¹ := max_eq_right h1
    calc _ ≤ ‖φ₂ (x : AdelicGLn.AdelicGL K n)‖ * ‖φ₁ (y : AdelicGLn.AdelicGL K n)‖ *
          ∑' ξ : Matrix (Fin n) (Fin n) K, ‖Φ (((centralSection K n t *
            (x : AdelicGLn.AdelicGL K n)⁻¹ : AdelicGLn.AdelicGL K n) :
              Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ *
                ((y : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]))‖ :=
          mul_le_mul_of_nonneg_left hGL.2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ C₁ * (max 1 (t : ℝ)⁻¹) ^ M₁ := hb
      _ ≤ C₁ * (t : ℝ) ^ (-max M₁ 0) := by
          rw [hmax, Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
          exact mul_le_mul_of_nonneg_left (rpow_le_of_one_lt h1) hC₁0
  · have := (hD x x.2 y y.2 t (not_lt.1 ht)).2
    simp_rw [e] at this
    exact this
end GroundTheory.Automorphic.GJGlobal
