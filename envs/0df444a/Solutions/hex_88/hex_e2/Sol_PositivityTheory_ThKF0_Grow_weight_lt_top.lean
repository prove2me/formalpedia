-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.weight_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:15:23.512074+00:00
-- url     : https://prove2.me/submissions/effa5f16-0503-4ad8-a8ac-516ba9e81902

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem
import Theorems.hex_34.hex_a3.Thm_PositivityTheory_ThKF0_Grow_borelV
import Theorems.hex_5d.hex_5d.Thm_PositivityTheory_ThKF0_Split_volume_isAddHaar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF0.Grow
theorem _root_.solution : ∃ k : ℕ, ∀ K : ℝ, ∫⁻ z : V F κ, ‖((K * ((1 + ‖z‖) ^ k)⁻¹ : ℝ) : ℂ)‖ₑ ^ 2 < ⊤ := by
  haveI := volume_isAddHaar F κ
  haveI := borelV (F := F) (κ := κ)
  refine ⟨Module.finrank ℝ (V F κ) + 1, fun K => ?_⟩
  have h := (integrable_one_add_norm (E := V F κ) (μ := volume) (r := ((2 * (Module.finrank ℝ (V F κ) + 1) : ℕ) : ℝ))
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (V F κ))])).const_mul (K ^ 2)
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) h.2
  beta_reduce
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← enorm_pow, ← Complex.ofReal_pow, ← ofReal_norm_eq_enorm,
    ← ofReal_norm_eq_enorm, Complex.norm_real, mul_pow, inv_pow, ← pow_mul, mul_comm _ 2]
end PositivityTheory.ThKF0.Grow
