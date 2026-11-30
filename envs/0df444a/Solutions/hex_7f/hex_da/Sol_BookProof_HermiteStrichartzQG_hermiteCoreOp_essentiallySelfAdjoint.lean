-- Prove2me | solution 1 for BookProof.HermiteStrichartzQG.hermiteCoreOp_essentiallySelfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T11:12:02.250335+00:00
-- url     : https://prove2.me/submissions/cd85d9e3-a12d-4f62-b9de-a9f5aa8f35ec

-- Generated from ChapterStrichartzHermiteQG.lean — solution of BookProof.HermiteStrichartzQG.hermiteCoreOp_essentiallySelfAdjoint
import Mathlib
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Theorems.hex_f6.hex_b0.Thm_BookProof_HermiteStrichartzQG_hermiteCoreOp_deficiencyTrivialAt
import Theorems.hex_b0.hex_84.Thm_BookProof_QuantumGravityDensitized_strichartz_esa_of_finiteSpeed
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.HermiteStrichartzQG




open MeasureTheory BookProof.HermiteCore BookProof.FarisLavine
open BookProof.QuantumGravityDensitized

set_option maxHeartbeats 1000000 in
theorem solution (lam : ℕ → ℝ) :
    EssentiallySelfAdjointOn hermiteCore (hermiteCoreOp lam) := strichartz_esa_of_finiteSpeed _ fun _ hz => hermiteCoreOp_deficiencyTrivialAt lam hz
