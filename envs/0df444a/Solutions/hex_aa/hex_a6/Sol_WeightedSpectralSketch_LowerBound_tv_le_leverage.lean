-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.tv_le_leverage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:09:41.218253+00:00
-- url     : https://prove2.me/submissions/8a7e23fb-84b8-4668-a761-e27031775083

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat
import Theorems.hex_32.hex_41.Thm_WeightedSpectralSketch_LowerBound_tv_le_leverage_nonneg

open MeasureTheory Matrix
open scoped ENNReal

open WeightedSpectralSketch.LowerBound in
theorem solution {E : Type*} [Fintype E] [DecidableEq E] {N : ℕ} (A : Matrix (Fin N) E ℝ)
    (w : E → ℝ) (hw : ∀ e, 0 < w e) (q : E) :
    FoundationsRL.DECLower.tvDist (sketchLaw A w (Pi.single q 1)) (sketchLaw A w 0) ≤
      Real.sqrt
        (min 1 (10 * lev (fun e : {e : E // e ≠ q} => w e.1 • Aᵀ e.1) (Aᵀ q))).toReal :=
  tv_le_leverage_nonneg A w (fun e => (hw e).le) q
