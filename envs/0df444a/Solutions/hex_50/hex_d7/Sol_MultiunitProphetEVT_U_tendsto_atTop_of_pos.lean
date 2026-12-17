-- Prove2me | solution 1 for MultiunitProphetEVT.U_tendsto_atTop_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:23:28.563381+00:00
-- url     : https://prove2.me/submissions/510d983c-ed2c-46ac-84e0-ac648b2faf40

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_bf.hex_18.Thm_MultiunitProphetEVT_frechet_quantile_regVar

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 < γ)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    Tendsto (fun n : ℕ => U μ n) atTop atTop :=
  (frechet_quantile_regVar μ γ hγ hD).1.comp tendsto_natCast_atTop_atTop
