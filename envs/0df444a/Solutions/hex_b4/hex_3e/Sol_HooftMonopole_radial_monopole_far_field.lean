-- Prove2me | solution 1 for HooftMonopole.radial_monopole_far_field
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @steinfurt
-- created : 2026-12-11T16:02:14.999068+00:00
-- url     : https://prove2.me/submissions/d400e0f4-134a-496e-ba90-fa6f5d39d3e8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial
import Theorems.hex_25.hex_fc.Thm_HooftMonopole_higgs_far_field
import Theorems.hex_3a.hex_7d.Thm_HooftMonopole_hedgehog_emField_dirac

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace

theorem solution (e lam F : ℝ) (he : 0 < e) (hF : 0 < F) (q w : ℝ → ℝ)
    (h : HooftMonopole.IsRadialMonopole e lam F q w) :
    Tendsto (fun x : HooftMonopole.Space =>
        HooftMonopole.hedgehogHiggs q x - (F / ‖x‖) • x)
      (cocompact HooftMonopole.Space) (𝓝 0) ∧
      ∀ i j : Fin 3,
        Tendsto (fun x : HooftMonopole.Space =>
            ‖x‖ ^ 2 * HooftMonopole.emField e (HooftMonopole.hedgehogHiggs q)
                (HooftMonopole.hedgehogGauge w) i j x +
              (1 / e) * ∑ a, HooftMonopole.levi i j a * (x a / ‖x‖))
          (cocompact HooftMonopole.Space) (𝓝 0) := by
  obtain ⟨C, κ, hC, hκ, hb⟩ := h.2.2.2.2
  have hev1 : ∀ᶠ x : HooftMonopole.Space in cocompact HooftMonopole.Space, (1 : ℝ) ≤ ‖x‖ :=
    tendsto_norm_cocompact_atTop (E := HooftMonopole.Space) |>.eventually (eventually_ge_atTop 1)
  -- The profile is eventually positive: the exponentially small correction cannot beat `F/r`.
  have hqpos : ∀ᶠ x : HooftMonopole.Space in cocompact HooftMonopole.Space, 0 < q ‖x‖ := by
    have h1d : Tendsto (fun r : ℝ => C * (r * Real.exp (-(κ * r)))) atTop (𝓝 0) := by
      have hbase : Tendsto (fun r : ℝ => r ^ (1 : ℝ) * Real.exp (-κ * r)) atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 κ hκ
      have h' : Tendsto (fun r : ℝ => r * Real.exp (-κ * r)) atTop (𝓝 0) := by
        simpa using hbase
      simpa [mul_comm, mul_left_comm, mul_assoc] using h'.const_mul C
    have hlt : ∀ᶠ r : ℝ in atTop, C * (r * Real.exp (-(κ * r))) < F :=
      h1d.eventually (Iio_mem_nhds hF)
    have hlt' : ∀ᶠ x : HooftMonopole.Space in cocompact HooftMonopole.Space,
        C * (‖x‖ * Real.exp (-(κ * ‖x‖))) < F :=
      (tendsto_norm_cocompact_atTop (E := HooftMonopole.Space)).eventually hlt
    filter_upwards [hlt', hev1] with x hx hx1
    have hr : 0 < ‖x‖ := by linarith
    have h1 : |q ‖x‖ - F / ‖x‖| ≤ C * Real.exp (-(κ * ‖x‖)) := (hb ‖x‖ hx1).1
    have hx' : C * Real.exp (-(κ * ‖x‖)) < F / ‖x‖ := by
      rw [lt_div_iff₀ hr]
      calc C * Real.exp (-(κ * ‖x‖)) * ‖x‖
          = C * (‖x‖ * Real.exp (-(κ * ‖x‖))) := by ring
        _ < F := hx
    linarith [(abs_le.mp h1).1]
  refine ⟨HooftMonopole.higgs_far_field e lam F q w h, ?_⟩
  intro i j
  have hzero : ∀ᶠ x : HooftMonopole.Space in cocompact HooftMonopole.Space,
      ‖x‖ ^ 2 * HooftMonopole.emField e (HooftMonopole.hedgehogHiggs q)
          (HooftMonopole.hedgehogGauge w) i j x +
        (1 / e) * ∑ a, HooftMonopole.levi i j a * (x a / ‖x‖) = 0 := by
    filter_upwards [hqpos, hev1] with x hqx hx1
    have hr : 0 < ‖x‖ := by linarith
    have hx0 : x ≠ 0 := norm_pos_iff.mp hr
    rw [HooftMonopole.hedgehog_emField_dirac e he q w x hx0 h.1 h.2.1 hqx i j]
    have hsum : ∑ a, HooftMonopole.levi i j a * (x a / ‖x‖)
        = (1 / ‖x‖) * ∑ a, HooftMonopole.levi i j a * x a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp
    rw [hsum]
    field_simp
    ring
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [hzero] with x hx using hx.symm
