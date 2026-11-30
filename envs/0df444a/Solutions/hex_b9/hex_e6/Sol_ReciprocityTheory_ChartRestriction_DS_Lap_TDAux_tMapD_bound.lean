-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.tMapD_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:27:58.82959+00:00
-- url     : https://prove2.me/submissions/7fd525c6-fc7b-4986-960b-1db51318c2ae

import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
import Theorems.hex_e1.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_frob_pos
import Theorems.hex_a6.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_n_pos
import Theorems.hex_a1.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_cJd_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
theorem _root_.solution {σ : Mat k r → (H →L[ℂ] H)} {x₀ : Mat k r} {w : H} {a : ℝ}
    (x₁ : Fin (2 * r + k + 1) → ℂ) {f : Fin (2 * r + k + 1) → H} (hf : ∀ c, Qp ε σ x₀ w a (f c)) :
    ∃ C : ℝ, ∀ g, Formalism.REAL.inUJ ε g → ‖tMapD σ x₁ x₀ w f g‖ ≤ C * frob g ^ (1 - a) := by
  choose C hC using fun c => (hf c).2
  refine ⟨(∑ j, ‖x₁ j‖) * ∑ c, C c, fun g hg => ?_⟩
  have hG := frob_pos n_pos hg
  have e : frob g ^ (1 - a) = frob g * frob g ^ (-a) := by
    rw [sub_eq_add_neg, Real.rpow_add hG, Real.rpow_one]
  rw [e]
  unfold tMapD
  refine (norm_sum_le Finset.univ (fun c => cJd x₁ (Pi.single c 1) g * coefX σ x₀ w (f c) g)).trans ?_
  calc ∑ c, ‖cJd x₁ (Pi.single c 1) g * coefX σ x₀ w (f c) g‖ ≤
        ∑ c, ((∑ j, ‖x₁ j‖) * frob g) * (C c * frob g ^ (-a)) := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [norm_mul]
        exact mul_le_mul (cJd_bound x₁ c hg) (hC c g hg) (norm_nonneg _)
          (mul_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _) hG.le)
    _ = (∑ j, ‖x₁ j‖) * (∑ c, C c) * (frob g * frob g ^ (-a)) := by
        have h3 : ∀ c, ((∑ j, ‖x₁ j‖) * frob g) * (C c * frob g ^ (-a)) =
            ((∑ j, ‖x₁ j‖) * (frob g * frob g ^ (-a))) * C c := fun c => by ring
        rw [Finset.sum_congr rfl (fun c _ => h3 c), ← Finset.mul_sum]
        ring
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
