-- Prove2me | solution 1 for BookProof.EsaClosure.isSelfAdjointExtension_of_positive
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-13T07:50:11.339559+00:00
-- url     : https://prove2.me/submissions/4b8392b1-3b7c-4ed4-bd73-0fc7692e237b

-- Generated from ChapterEsaClosure.lean — solution of BookProof.EsaClosure.isSelfAdjointExtension_of_positive
import Mathlib
import Definitions.hex_75.hex_1a.Def_ChapterEsaClosure
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
open BookProof.EsaClosure




open Filter Topology


open BookProof.FarisLavine BookProof.NavierStokesFlow BookProof.HashimotoShiftInvert
open BookProof.HermiteGalerkin
open BookProof.YangMillsFriedrichs

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}

set_option maxHeartbeats 1000000 in
theorem solution {D Dom : Submodule ℂ F} {H : D →ₗ[ℂ] F}
    {A : Dom →ₗ[ℂ] F} (h : IsPositiveSelfAdjointExtension H A) : IsSelfAdjointExtension H A := ⟨h.1, h.2.1, h.2.2.2⟩
