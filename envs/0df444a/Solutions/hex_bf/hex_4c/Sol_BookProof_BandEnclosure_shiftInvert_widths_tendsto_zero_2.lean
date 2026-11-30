-- Prove2me | solution 2 for BookProof.BandEnclosure.shiftInvert_widths_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-29T23:02:29.438254+00:00
-- url     : https://prove2.me/submissions/605c968d-31a2-4680-bd25-d7f28ab6190e

-- Generated from ChapterBandEnclosure.lean — solution of BookProof.BandEnclosure.shiftInvert_widths_tendsto_zero
import Mathlib
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Definitions.hex_3e.hex_24.Def_ChapterFriedrichsFormGap
import Definitions.hex_a2.hex_fb.Def_ChapterYangMillsFriedrichsLimit
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_1f.hex_13.Def_ChapterSirkRitzSpectrum
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_70.hex_ed.Def_ChapterH8
import Definitions.hex_48.hex_aa.Def_ChapterH6
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
open BookProof.BandEnclosure











noncomputable section

open Filter Topology


open BookProof.FockOneParticleGap BookProof.FockSecondQuantization
open BookProof.ChapterH6 BookProof.ChapterH8















open BookProof.HermiteGalerkin BookProof.YangMillsFriedrichs
open BookProof.YangMillsFriedrichsLimit BookProof.ChapterSirkRitzSpectrum

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]













open BookProof.FarisLavine BookProof.HermiteGalerkin BookProof.YangMillsFriedrichs
open BookProof.HashimotoShiftInvert BookProof.FriedrichsExtension
open BookProof.FriedrichsFormGap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

set_option maxHeartbeats 1000000 in
theorem solution {lo hi : ℕ → ℝ} {nu gam : ℝ} (hnu : nu ≠ 0)
    (hlo : Tendsto lo atTop (𝓝 nu)) (hhi : Tendsto hi atTop (𝓝 nu)) :
    Tendsto (fun m => ((lo m)⁻¹ - gam) - ((hi m)⁻¹ - gam)) atTop (𝓝 0) := by

  have h1 : Tendsto (fun m => (lo m)⁻¹) atTop (𝓝 nu⁻¹) := hlo.inv₀ hnu
  have h2 : Tendsto (fun m => (hi m)⁻¹) atTop (𝓝 nu⁻¹) := hhi.inv₀ hnu
  have := (h1.sub_const gam).sub (h2.sub_const gam)
  simpa using this
