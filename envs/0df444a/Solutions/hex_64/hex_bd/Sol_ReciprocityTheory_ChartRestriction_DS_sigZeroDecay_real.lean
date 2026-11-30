-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.sigZeroDecay_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:02:34.341147+00:00
-- url     : https://prove2.me/submissions/1513a57d-50ad-4f3c-8ad4-abf4f9cf0e32

import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_da.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroDecay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {h c s N G : ℝ} (hh : 0 < h) (hc : 1 ≤ c) (hN : 0 < N)
    (hG : 0 < G) (hGle : G ≤ N * Real.exp s) :
    Real.exp (-(h / 8) * min (s ^ 2) (s / c)) ≤
      (Real.exp (h / (8 * c)) * N ^ (h / (8 * c))) * G ^ (-(h / (8 * c))) := by
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc
  have ha : 0 < h / (8 * c) := by positivity
  have hlog : Real.log G ≤ Real.log N + s := by
    have h1 := Real.log_le_log hG hGle
    rwa [Real.log_mul hN.ne' (Real.exp_pos s).ne', Real.log_exp] at h1
  have hcs : c * (s / c) = s := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  have hmin : s - 1 ≤ c * min (s ^ 2) (s / c) := by
    rcases min_cases (s ^ 2) (s / c) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
      nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg s), sq_nonneg (s - 1)]
    · rw [h1, hcs]
      linarith
  have hh8 : h / 8 = c * (h / (8 * c)) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [Real.rpow_def_of_pos hN, Real.rpow_def_of_pos hG, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, hh8]
  nlinarith [mul_le_mul_of_nonneg_left hmin ha.le, mul_le_mul_of_nonneg_left hlog ha.le]
end ReciprocityTheory.ChartRestriction.DS
