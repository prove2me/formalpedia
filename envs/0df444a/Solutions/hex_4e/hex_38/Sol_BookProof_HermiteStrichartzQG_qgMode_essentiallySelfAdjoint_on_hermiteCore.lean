-- Prove2me | solution 1 for BookProof.HermiteStrichartzQG.qgMode_essentiallySelfAdjoint_on_hermiteCore
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T11:12:08.3249+00:00
-- url     : https://prove2.me/submissions/d3e43ed0-cf85-435a-ac46-4adcc8b38a82

-- Generated from ChapterStrichartzHermiteQG.lean — solution of BookProof.HermiteStrichartzQG.qgMode_essentiallySelfAdjoint_on_hermiteCore
import Mathlib
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Theorems.hex_7f.hex_da.Thm_BookProof_HermiteStrichartzQG_hermiteCoreOp_essentiallySelfAdjoint
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
open BookProof.HermiteStrichartzQG




open MeasureTheory BookProof.HermiteCore BookProof.FarisLavine
open BookProof.QuantumGravityDensitized

set_option maxHeartbeats 1000000 in
theorem solution (a b V : ℕ → ℝ) :
    EssentiallySelfAdjointOn hermiteCore (hermiteCoreOp (qgModeSymbol a b V)) := hermiteCoreOp_essentiallySelfAdjoint _
