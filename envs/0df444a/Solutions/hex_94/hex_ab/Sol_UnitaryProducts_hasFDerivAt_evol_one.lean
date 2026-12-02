-- Prove2me | solution 1 for UnitaryProducts.hasFDerivAt_evol_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:23:49.418895+00:00
-- url     : https://prove2.me/submissions/786c68c8-2f55-4cb1-8e2d-0b0581b1448e

module
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Theorems.hex_1b.hex_8a.Thm_UnitaryProducts_norm_evol_sub_evol_le_exp
public import Theorems.hex_fe.hex_f4.Thm_UnitaryProducts_norm_evol_duhamel_two_le
public import Theorems.hex_8b.hex_5e.Thm_UnitaryProducts_evolDeriv_apply

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open scoped Real
open NormedSpace Complex Set MeasureTheory UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution [NeZero d] {X₀ : 𝕄} (hX₀ : X₀.IsHermitian) :
    HasFDerivAt (fun X : 𝕄 ↦ evol X 1) (evolDeriv X₀) X₀ := by
  set M : ℝ := Real.exp (‖X₀‖ + 1) with hMdef
  have hM0 : 0 < M := Real.exp_pos _
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hδ0 : 0 < min 1 (ε / M) := lt_min zero_lt_one (by positivity)
  have hball : ∀ᶠ X in nhds X₀, ‖X - X₀‖ ≤ min 1 (ε / M) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds X₀ hδ0) fun X hX ↦ (mem_ball_iff_norm.mp hX).le
  filter_upwards [hball] with X hX
  have hx1 : ‖X - X₀‖ ≤ 1 := hX.trans (min_le_left _ _)
  have hx2 : ‖X - X₀‖ ≤ ε / M := hX.trans (min_le_right _ _)
  have hQ : ∀ v ∈ Icc (0 : ℝ) 1, ‖evol X v - evol X₀ v‖ ≤ ‖X - X₀‖ * M := by
    intro v hv
    have hv1 : |v| ≤ 1 := by rw [abs_of_nonneg hv.1]; exact hv.2
    refine (norm_evol_sub_evol_le_exp X X₀ hv1).trans ?_
    have hnt : ‖X‖ ≤ ‖X₀‖ + ‖X - X₀‖ := by simpa using norm_add_le X₀ (X - X₀)
    have hmax : max ‖X‖ ‖X₀‖ ≤ ‖X₀‖ + 1 := max_le (by linarith) (by linarith)
    calc |v| * ‖X - X₀‖ * Real.exp (max ‖X‖ ‖X₀‖)
        ≤ 1 * ‖X - X₀‖ * Real.exp (‖X₀‖ + 1) := by gcongr
      _ = ‖X - X₀‖ * M := by rw [one_mul, hMdef]
  have hR := norm_evol_duhamel_two_le (A := X) (B := X₀) hX₀ hQ
  have hid : evol X 1 - evol X₀ 1 - evolDeriv X₀ (X - X₀)
      = evol X 1 - evol X₀ 1 + I • (evol X₀ 1 * phiSeries (I • adL X₀) (X - X₀)) := by
    rw [evolDeriv_apply, neg_smul, sub_neg_eq_add]
  change ‖evol X 1 - evol X₀ 1 - evolDeriv X₀ (X - X₀)‖ ≤ ε * ‖X - X₀‖
  rw [hid]
  exact hR.trans (mul_le_mul_of_nonneg_right ((le_div_iff₀ hM0).mp hx2) (norm_nonneg _))
end UnitaryProducts
