-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibPt.dens2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:04:35.336617+00:00
-- url     : https://prove2.me/submissions/b924ca8d-eb95-4e3d-9b89-65e314d3d921

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_6a.hex_4c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCIsHermitian
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_21.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContDiffAtFrameEntry
import Definitions.hex_f9.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogSineMongeAmpereNormalizedStatement
import Definitions.hex_fe.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHolomorphicNormalFrameStatement
import Definitions.hex_b1.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalUnitaryNormalFrame2x2Statement
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralNormSqMobDMulCompMobStatement
import Definitions.hex_f0.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusChangeOfVariablesPairStatement
import Definitions.hex_f9.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticAtMobiusDetJacobianEqStatement
import Definitions.hex_9d.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MobiusPairAnalyticDetJacobianEqStatement
import Definitions.hex_84.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogSineMongeAmpereIntegral
import Theorems.hex_ff.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_hess_xi
import Theorems.hex_61.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_maDens_congr_hess
import Theorems.hex_a5.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_analyticAt_tail2
import Theorems.hex_04.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_contDiffAt_xi_coord
import Theorems.hex_54.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_contDiffAt_base
import Theorems.hex_a6.hex_ae.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibPt_hess_lin
import Theorems.hex_7d.hex_56.Thm_GlobalTheory_T_mobius_pair_analytic_det_jacobian_eq
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_0d.hex_23.Thm_PositivityTheory_Xgp_fib_hess_J_add
import Theorems.hex_b1.hex_5c.Thm_PositivityTheory_Xgp_fib_hess_J_comp
import Theorems.hex_b7.hex_35.Thm_PositivityTheory_Xgp_fib_hess_J_mul
import Theorems.hex_b9.hex_9e.Thm_ReciprocityTheory_AnForm_A_maDens_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibPt
namespace GlobalTheory.CompanionTheory.Ar.PB.FibPt
theorem _root_.solution : ∀ (d m : ℕ) (u : ℕ → Fin 2 → ℝ) (G g : (Fin d → ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (α : (Fin d → ℂ) → ℝ) (y : Fin d → ℂ), (∀ᶠ y' in 𝓝 y, (G y').PosDef) → (∀ p q, ContDiffAt ℝ 2 (fun y' => G y' p q) y) → ContDiffAt ℝ 2 α y → (∀ p q, Differentiable ℂ fun y' => g y' p q) → IsUnit (g y).det → ∀ a₀ a₁ : ℂ, GlobalTheory.CompanionTheory.Ar.PB.FibPt.den (g y) a₀ ≠ 0 → GlobalTheory.CompanionTheory.Ar.PB.FibPt.den (g y) a₁ ≠ 0 → maDens (fun (r : Fin (d + 2)) (z : Fin (d + 2) → ℂ) => if (r : ℕ) < m then u r 0 * xiPot ((g (Fin.tail (Fin.tail z)))ᴴ * G (Fin.tail (Fin.tail z)) * g (Fin.tail (Fin.tail z))) (z 0) + u r 1 * xiPot ((g (Fin.tail (Fin.tail z)))ᴴ * G (Fin.tail (Fin.tail z)) * g (Fin.tail (Fin.tail z))) (z 1) else α (Fin.tail (Fin.tail z))) (Fin.cons a₀ (Fin.cons a₁ y)) = (Complex.normSq (GlobalTheory.CompanionTheory.Ar.PB.FibPt.mobD (g y) a₀) * Complex.normSq (GlobalTheory.CompanionTheory.Ar.PB.FibPt.mobD (g y) a₁)) * maDens (fun (r : Fin (d + 2)) (z : Fin (d + 2) → ℂ) => if (r : ℕ) < m then u r 0 * xiPot (G (Fin.tail (Fin.tail z))) (z 0) + u r 1 * xiPot (G (Fin.tail (Fin.tail z))) (z 1) else α (Fin.tail (Fin.tail z))) (Fin.cons (GlobalTheory.CompanionTheory.Ar.PB.FibPt.mob (g y) a₀) (Fin.cons (GlobalTheory.CompanionTheory.Ar.PB.FibPt.mob (g y) a₁) y)) := by
  intro d m u G g α y hG hC hα hg hu a₀ a₁ h₀ h₁
  obtain ⟨han, hjac⟩ := GlobalTheory.T.mobius_pair_analytic_det_jacobian_eq d g hg y a₀ a₁ h₀ h₁
  have c0 : ∀ b₀ b₁ : ℂ, (Fin.cons b₀ (Fin.cons b₁ y) : Fin (d + 2) → ℂ) 0 = b₀ := fun _ _ => rfl
  have c1 : ∀ b₀ b₁ : ℂ, (Fin.cons b₀ (Fin.cons b₁ y) : Fin (d + 2) → ℂ) 1 = b₁ := fun _ _ => rfl
  let T : (Fin (d + 2) → ℂ) → (Fin d → ℂ) := fun z => Fin.tail (Fin.tail z)
  have hTa : ∀ z₀, AnalyticAt ℂ T z₀ := fun z₀ => analyticAt_tail2 z₀
  have hTc : ∀ b₀ b₁ : ℂ, T (Fin.cons b₀ (Fin.cons b₁ y)) = y := fun b₀ b₁ => by simp [T]
  have hτ : mob2 g (Fin.cons a₀ (Fin.cons a₁ y)) = Fin.cons (mob (g y) a₀) (Fin.cons (mob (g y) a₁) y) := by
    have ht : Fin.tail (Fin.tail (Fin.cons a₀ (Fin.cons a₁ y) : Fin (d + 2) → ℂ)) = y := hTc a₀ a₁
    simp only [mob2, ht, c0, c1]
  let φ : Fin (d + 2) → (Fin (d + 2) → ℂ) → ℝ :=
    fun r z => if (r : ℕ) < m then u r 0 * xiPot (G (Fin.tail (Fin.tail z))) (z 0) +
      u r 1 * xiPot (G (Fin.tail (Fin.tail z))) (z 1) else α (Fin.tail (Fin.tail z))
  have hφ : ∀ r, ContDiffAt ℝ 2 (φ r) (mob2 g (Fin.cons a₀ (Fin.cons a₁ y))) := by
    intro r
    rw [hτ]
    by_cases h : (r : ℕ) < m
    · simp only [φ, h, if_true]
      exact (contDiffAt_const.mul (contDiffAt_xi_coord G (hTa _) 0 (by rw [hTc]; exact hG.self_of_nhds)
        (by rw [hTc]; exact hC))).add (contDiffAt_const.mul (contDiffAt_xi_coord G (hTa _) 1
          (by rw [hTc]; exact hG.self_of_nhds) (by rw [hTc]; exact hC)))
    · simp only [φ, h, if_false]
      exact contDiffAt_base α (T := T) (hTa _) (by rw [hTc]; exact hα)
  have step := ReciprocityTheory.AnForm.A.maDens_comp φ (mob2 g) _ han hφ
  rw [hjac, hτ, Complex.normSq_mul] at step
  rw [mul_comm, ← step]
  apply maDens_congr_hess
  intro r
  by_cases h : (r : ℕ) < m
  · have e : φ r ∘ mob2 g = fun z => u r 0 * xiPot (G (T z)) (mob (g (T z)) (z 0)) +
        u r 1 * xiPot (G (T z)) (mob (g (T z)) (z 1)) := by
      funext z
      have e0 : mob2 g z 0 = mob (g (T z)) (z 0) := rfl
      have e1 : mob2 g z 1 = mob (g (T z)) (z 1) := rfl
      have e2 : Fin.tail (Fin.tail (mob2 g z)) = T z := by simp [mob2, T]
      simp only [Function.comp, φ, h, if_true, e0, e1, e2, T]
    rw [e]
    simp only [h, if_true]
    have x0 := hess_xi G g (hTa (Fin.cons a₀ (Fin.cons a₁ y))) 0 (by rw [hTc]; exact hG) (by rw [hTc]; exact hC) hg
      (by rw [hTc]; exact hu) (by rw [hTc, c0]; exact h₀)
    have x1 := hess_xi G g (hTa (Fin.cons a₀ (Fin.cons a₁ y))) 1 (by rw [hTc]; exact hG) (by rw [hTc]; exact hC) hg
      (by rw [hTc]; exact hu) (by rw [hTc, c1]; exact h₁)
    exact hess_lin _ _ x0.1 x1.1 x0.2.1 x1.2.1 x0.2.2 x1.2.2
  · have e : φ r ∘ mob2 g = fun z => α (Fin.tail (Fin.tail z)) := by
      funext z
      have e2 : Fin.tail (Fin.tail (mob2 g z)) = Fin.tail (Fin.tail z) := by simp [mob2]
      simp only [Function.comp, φ, h, if_false, e2]
    rw [e]
    simp only [h, if_false]
end GlobalTheory.CompanionTheory.Ar.PB.FibPt
