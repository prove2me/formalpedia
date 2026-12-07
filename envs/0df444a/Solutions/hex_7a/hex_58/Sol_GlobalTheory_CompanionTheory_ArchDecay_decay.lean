-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ArchDecay.decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:46:45.875054+00:00
-- url     : https://prove2.me/submissions/876c3f21-af37-402e-aea6-e063efab7371

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_45.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaKernelFormulaStatement
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
import Definitions.hex_e6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionLocalBoundContinuous
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArchDecay
namespace GlobalTheory.CompanionTheory.ArchDecay
theorem _root_.solution (N : ℕ) (α : ℝ) (hα : 0 < α) :
    ∃ B : ℝ, ∀ s : ℝ, 0 ≤ s → s ^ N * (1 + s) ^ 4 * Real.exp (-α * s ^ 2) ≤ B := by
  refine ⟨2 ^ (N + 4) * ((N + 4).factorial / α ^ (N + 4)) * Real.exp α, fun s hs => ?_⟩
  set k := N + 4 with hk
  have hαk : 0 < α ^ k := pow_pos hα k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have h1 : s ^ N * (1 + s) ^ 4 ≤ (1 + s) ^ k := by
    rw [hk, pow_add]
    gcongr
    linarith
  have h2 : (1 + s) ^ k ≤ (2 * (1 + s ^ 2)) ^ k := by
    apply pow_le_pow_left₀ (by linarith)
    nlinarith [sq_nonneg (s - 1), sq_nonneg s]
  have h3 : (α * (1 + s ^ 2)) ^ k / k.factorial ≤ Real.exp (α * (1 + s ^ 2)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) k
  have h4 : (1 + s ^ 2) ^ k ≤ k.factorial / α ^ k * Real.exp (α * (1 + s ^ 2)) := by
    rw [mul_pow, div_le_iff₀ hf] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ hαk]
    nlinarith
  have h5 : Real.exp (α * (1 + s ^ 2)) * Real.exp (-α * s ^ 2) = Real.exp α := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hE : 0 < Real.exp (-α * s ^ 2) := Real.exp_pos _
  calc s ^ N * (1 + s) ^ 4 * Real.exp (-α * s ^ 2)
      ≤ (2 ^ k * (k.factorial / α ^ k * Real.exp (α * (1 + s ^ 2)))) * Real.exp (-α * s ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hE.le
        calc s ^ N * (1 + s) ^ 4 ≤ (2 * (1 + s ^ 2)) ^ k := h1.trans h2
          _ = 2 ^ k * (1 + s ^ 2) ^ k := mul_pow _ _ _
          _ ≤ _ := by gcongr
    _ = 2 ^ k * (k.factorial / α ^ k) * (Real.exp (α * (1 + s ^ 2)) * Real.exp (-α * s ^ 2)) := by
        ring
    _ = _ := by rw [h5]
end GlobalTheory.CompanionTheory.ArchDecay
