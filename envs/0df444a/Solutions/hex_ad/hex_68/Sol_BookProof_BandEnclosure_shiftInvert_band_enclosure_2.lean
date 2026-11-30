-- Prove2me | solution 2 for BookProof.BandEnclosure.shiftInvert_band_enclosure
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-29T22:50:51.447915+00:00
-- url     : https://prove2.me/submissions/8c861e17-943d-415e-b94c-9a0dab8719ef

-- Generated from ChapterBandEnclosure.lean — solution of BookProof.BandEnclosure.shiftInvert_band_enclosure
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
theorem solution {lo hi : ℕ → ℝ} {nu lam gam : ℝ}
    (hlopos : ∀ m, 0 < lo m) (hband : ∀ m, nu ∈ Set.Icc (lo m) (hi m))
    (hmap : lam = nu⁻¹ - gam) :
    ∀ m, lam ∈ Set.Icc ((hi m)⁻¹ - gam) ((lo m)⁻¹ - gam) := by

  intro m
  obtain ⟨h1, h2⟩ := hband m
  have hnu : 0 < nu := lt_of_lt_of_le (hlopos m) h1
  subst hmap
  constructor
  · gcongr
  · gcongr
    exact hlopos m
