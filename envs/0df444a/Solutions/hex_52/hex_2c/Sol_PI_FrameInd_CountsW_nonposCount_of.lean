-- Prove2me | solution 1 for PI.FrameInd.CountsW.nonposCount_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:57:55.41336+00:00
-- url     : https://prove2.me/submissions/7c08aab3-2c87-4480-9084-ee1de18f11cc

import Definitions.hex_9b.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameInduction_NonposCount
import Definitions.hex_92.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameInduction_Counts
import Theorems.hex_99.hex_64.Thm_PI_FrameInd_CountsW_extZ_apply
import Theorems.hex_b7.hex_32.Thm_PI_FrameInd_CountsW_extZ_eq_zero
import Theorems.hex_b8.hex_c0.Thm_PI_FrameInd_CountsW_U_eq_zero
import Theorems.hex_0f.hex_ec.Thm_PI_FrameInd_CountsW_re_diag
import Theorems.hex_c2.hex_21.Thm_PI_FrameInd_Vc_inj
import Theorems.hex_6a.hex_f4.Thm_PI_FrameInd_herm_Vc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2
noncomputable section
open PI PI.FrameInd PI.FrameInd.CountsW
open PI.FrameInd
namespace PI.FrameInd.CountsW
theorem _root_.solution (hN : NegBound) : NonposCount := by
  intro k r z z' γ hs hp hdet
  set hA := isHerm k r z z' γ with hhA
  let q : Fin (r + 1) ⊕ Fin (r + 1) → Prop := fun i => ¬ 0 < hA.eigenvalues i
  let Φ : ({i // q i} → ℂ) →ₗ[ℂ] (Fin (2 * r + k + 1) → ℂ) :=
    (Matrix.mulVecLin (Vc k r z z' γ)).comp
      ((Matrix.mulVecLin (hA.eigenvectorUnitary : Matrix _ _ ℂ)).comp (extZ q))
  have hΦ : ∀ y, Φ y = Vc k r z z' γ *ᵥ ((hA.eigenvectorUnitary : Matrix _ _ ℂ) *ᵥ extZ q y) :=
    fun y => rfl
  have hre : ∀ y, (herm (Hpk k r) (Φ y) (Φ y)).re ≤ 0 := by
    intro y
    rw [hΦ, herm_Vc, re_diag]
    apply Finset.sum_nonpos
    intro i _
    rw [extZ_apply]
    split_ifs with h
    · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Complex.normSq_nonneg _)
    · simp
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    rw [hΦ] at hy
    exact extZ_eq_zero q y (U_eq_zero hA _ (Vc_inj k r z z' γ hdet _ hy))
  have h1 := hN k r (LinearMap.range Φ) (by rintro x ⟨y, rfl⟩; exact hre y)
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card] at h1
  exact h1
end PI.FrameInd.CountsW
