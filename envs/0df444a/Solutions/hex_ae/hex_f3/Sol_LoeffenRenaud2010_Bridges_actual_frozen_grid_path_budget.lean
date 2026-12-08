-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_frozen_grid_path_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:47:13.073457+00:00
-- url     : https://prove2.me/submissions/8bbe294b-9a92-4a57-98d5-bea4d89e4a5a

import Theorems.hex_da.hex_c1.Thm_LoeffenRenaud2010_Bridges_frozen_terminal_cell_cash_telescope
import Theorems.hex_f4.hex_1f.Thm_LoeffenRenaud2010_Bridges_discounted_interior_cell_cash_contact
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (x q α B : ℝ) (hq : 0 ≤ q) (hα : 0 ≤ α)
    (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (hG : ∀ z ∈ Icc 0 B, α ≤ deriv w z)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (h0 : u 0 = 0)
    (k : ℕ) (ω : Ω)
    (hA0 : 0 ≤ x-rightLimit D 0 ω) (hxB : x ≤ B)
    (hPost : ∀ i < k, 0 ≤ x+X.X (u (i+1)) ω-rightLimit D (u (i+1)) ω)
    (hPre : ∀ i < k, x+X.X (u (i+1)) ω-rightLimit D (u i) ω ≤ B)
    (hMono : Monotone (fun i => rightLimit D (u i) ω)) :
    let V := fun t => Real.exp (-q*(u t : ℝ)) * w (x+X.X (u t) ω-rightLimit D (u t) ω)
    let W := fun i => Real.exp (-q*(u (i+1) : ℝ)) * w (x+X.X (u (i+1)) ω-rightLimit D (u i) ω)
    let cash := fun i => α * (Real.exp (-q*(u (i+1):ℝ)) *
      (rightLimit D (u (i+1)) ω-rightLimit D (u i) ω))
    W k + (α*rightLimit D 0 ω+∑ i ∈ Finset.range k, cash i) ≤
      w x+∑ i ∈ Finset.range (k+1), (W i-V i) := by
  let V := fun t => Real.exp (-q*(u t : ℝ)) * w (x+X.X (u t) ω-rightLimit D (u t) ω)
  let W := fun i => Real.exp (-q*(u (i+1) : ℝ)) * w (x+X.X (u (i+1)) ω-rightLimit D (u i) ω)
  let cash := fun i => α * (Real.exp (-q*(u (i+1):ℝ)) *
      (rightLimit D (u (i+1)) ω-rightLimit D (u i) ω))
  let loss := fun i => W i-V (i+1)
  let drift := fun i => W i-V i
  have hd := hw.continuous_deriv_one
  have hD₀ : 0 ≤ rightLimit D 0 ω := by
    have H := dividendStrategy_le_rightLimit D hD ω 0
    simpa [hD.1 ω] using H
  have hInit : α*rightLimit D 0 ω ≤ w x - V 0 := by
    have hh := (LoeffenRenaud2010.Bridges.discounted_interior_cell_cash_contact
      w α B q 0 0 x (rightLimit D 0 ω) hα hD₀ hA0 hxB hw.continuous
      (fun z hz => hw.differentiable (by norm_num) z) hG hd.continuousOn hq le_rfl).1
    simpa [V,h0,X.X_zero] using hh
  have hC : ∀ i < k, cash i ≤ loss i := by
    intro i hi
    let d := rightLimit D (u (i+1)) ω-rightLimit D (u i) ω
    let p := x+X.X (u (i+1)) ω-rightLimit D (u i) ω
    have hPd : p-d = x+X.X (u (i+1)) ω-rightLimit D (u (i+1)) ω := by dsimp [p,d]; ring
    have h := (LoeffenRenaud2010.Bridges.discounted_interior_cell_cash_contact
      w α B q (u (i+1):ℝ) (u (i+1):ℝ) p d hα
      (sub_nonneg.mpr (hMono (Nat.le_succ i))) (hPd.symm ▸ hPost i hi) (hPre i hi) hw.continuous
      (fun z hz => hw.differentiable (by norm_num) z) hG hd.continuousOn hq le_rfl).1
    dsimp [cash,loss,W,V]
    rw [hPd] at h
    dsimp [d,p] at h
    nlinarith
  have hstep : ∀ i < k, V (i+1)+loss i=V i+drift i := by
    intro i hi; dsimp [loss,drift]; ring
  have Hend : W k ≤ V k+drift k := by dsimp [drift]; linarith
  have h := LoeffenRenaud2010.Bridges.frozen_terminal_cell_cash_telescope k V (W k)
    drift loss cash hstep hC Hend
  change W k + (α*rightLimit D 0 ω+∑ i ∈ Finset.range k, cash i) ≤ w x+∑ i ∈ Finset.range (k+1), drift i
  linarith
