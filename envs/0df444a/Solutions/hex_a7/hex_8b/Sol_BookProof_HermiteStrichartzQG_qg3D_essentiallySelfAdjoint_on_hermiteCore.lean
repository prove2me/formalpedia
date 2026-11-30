-- Prove2me | solution 1 for BookProof.HermiteStrichartzQG.qg3D_essentiallySelfAdjoint_on_hermiteCore
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T11:12:07.381543+00:00
-- url     : https://prove2.me/submissions/ab53fbff-b058-4cf0-a11f-49897f91a04f

-- Generated from ChapterStrichartzHermiteQG.lean — solution of BookProof.HermiteStrichartzQG.qg3D_essentiallySelfAdjoint_on_hermiteCore
import Mathlib
import Definitions.hex_4b.hex_42.Def_ChapterStrichartzHermiteQG
import Theorems.hex_7f.hex_da.Thm_BookProof_HermiteStrichartzQG_hermiteCoreOp_essentiallySelfAdjoint
import Definitions.hex_bd.hex_75.Def_ChapterHermiteFunctions
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.HermiteStrichartzQG




open MeasureTheory BookProof.HermiteCore BookProof.FarisLavine
open BookProof.QuantumGravityDensitized

set_option maxHeartbeats 1000000 in
theorem solution (xi : ℕ → Fin 3 → ℝ) (xiY V : ℕ → ℝ) :
    EssentiallySelfAdjointOn hermiteCore (qg3DHermiteHamiltonian xi xiY V) := hermiteCoreOp_essentiallySelfAdjoint _
