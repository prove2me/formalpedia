-- Prove2me | solution 1 for CortildKetels2026.gd_step
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:19:22.640312+00:00
-- url     : https://prove2.me/submissions/f7cfc53c-2876-4e79-9b5e-bf9134bef130

import Theorems.hex_7c.hex_0f.Thm_CortildKetels2026_with_eta
import Theorems.hex_6a.hex_1d.Thm_CortildKetels2026_gd_step_of_with_eta

open CortildKetels2026
open scoped InnerProductSpace RealInnerProductSpace Gradient

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ γ : ℝ) (hf : LSmooth L f) (hPL : PLIneq μ f)
    (hμ : 0 < μ) (hμL : μ < L) (hγ : 0 < γ) (hγL : γ < 2 / L) (x : E) :
    f (x - γ • ∇ f x) - (⨅ y, f y) ≤ gdRate L μ γ * (f x - ⨅ y, f y) := by
  have hL := hμ.trans hμL
  exact gd_step_of_with_eta f L μ γ hf hPL hμ hμL hγ hγL x
    (with_eta f L μ (min γ (1 / L)) hf hPL hμ hμL
      (lt_min hγ (one_div_pos.mpr hL)) (min_le_right _ _) x)
