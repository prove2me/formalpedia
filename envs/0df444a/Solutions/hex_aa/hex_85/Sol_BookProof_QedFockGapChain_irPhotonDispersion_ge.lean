-- Prove2me | solution 1 for BookProof.QedFockGapChain.irPhotonDispersion_ge
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-30T22:48:24.339004+00:00
-- url     : https://prove2.me/submissions/f0c1b375-e095-4e45-a1a8-9628328a5809

-- Generated from ChapterQedFockGapChain.lean — solution of BookProof.QedFockGapChain.irPhotonDispersion_ge
import Mathlib
import Definitions.hex_50.hex_87.Def_ChapterQedFockGapChain
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_31.hex_70.Def_ChapterFockDiagonalGapChain
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
open BookProof.QedFockGapChain



noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FarisLavine
open BookProof.HermiteGalerkin BookProof.HermiteCore
open BookProof.FockDiagonalGapChain BookProof.YangMillsFriedrichs
open MeasureTheory


variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

set_option maxHeartbeats 1000000 in
theorem solution (mu : ℝ) (p : ℕ → ℝ) (k : ℕ) :
    mu ≤ irPhotonDispersion mu p k := le_max_left _ _
