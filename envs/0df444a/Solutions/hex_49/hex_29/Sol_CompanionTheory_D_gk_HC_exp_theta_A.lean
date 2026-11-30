-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.exp_theta_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:44:42.922928+00:00
-- url     : https://prove2.me/submissions/5d395dbf-996b-4517-8839-29cfb59f6f55

import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Theorems.hex_1a.hex_40.Thm_CompanionTheory_D_gk_HC_Jm_sq_A

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution {Y : Matrix (Fin n) (Fin n) ℂ} (h : NormedSpace.exp Y ∈ Formalism.MainNotions.S.UJset ε) :
    NormedSpace.exp (Jm ε * (-Yᴴ) * Jm ε) = NormedSpace.exp Y := by
  have hJ : Jm ε * Jm ε = 1 := Jm_sq_A
  have hJi : (Jm ε)⁻¹ = Jm ε := Matrix.inv_eq_right_inv hJ
  have hJu : IsUnit (Jm ε) := ⟨⟨Jm ε, Jm ε, hJ, hJ⟩, rfl⟩
  set g := NormedSpace.exp Y with hg
  have hg' : gᴴ * Jm ε * g = Jm ε := h
  have hinv : (gᴴ)⁻¹ = Jm ε * g * Jm ε := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hg', hJ]
  calc NormedSpace.exp (Jm ε * (-Yᴴ) * Jm ε)
      = NormedSpace.exp (Jm ε * (-Yᴴ) * (Jm ε)⁻¹) := by rw [hJi]
    _ = Jm ε * NormedSpace.exp (-Yᴴ) * (Jm ε)⁻¹ := Matrix.exp_conj _ _ hJu
    _ = Jm ε * (gᴴ)⁻¹ * Jm ε := by rw [Matrix.exp_neg, Matrix.exp_conjTranspose, hJi]
    _ = g := by
        rw [hinv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.one_mul, Matrix.mul_assoc, hJ,
          Matrix.mul_one]
end CompanionTheory.D.gk.HC
