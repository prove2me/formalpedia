-- Prove2me | solution 1 for BookProof.NavierStokesFlow.ThreeComponent.velH_symmetricOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-09-13T07:56:45.773496+00:00
-- url     : https://prove2.me/submissions/f5bab0cf-00fc-40b1-9e11-0778ebba3a28

-- Generated from ChapterNavierStokesThreeComponent.lean — solution of BookProof.NavierStokesFlow.ThreeComponent.velH_symmetricOn
import Mathlib
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
import Theorems.hex_45.hex_0a.Thm_BookProof_NavierStokesFlow_SignedShift_listH_symmetricOn
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_18.hex_3f.Def_ChapterNavierStokesShiftHamiltonian
import Definitions.hex_30.hex_72.Def_ChapterNavierStokesSignedShift
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.ThreeComponent
















open scoped ENNReal



open BookProof.NavierStokesFlow.LpNat BookProof.FarisLavine BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.ShiftHamiltonian BookProof.NavierStokesFlow.SignedShift





































variable (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)

set_option maxHeartbeats 1000000 in
theorem solution : SymmetricOn (maxDom (velSym (velMu A c))) (velH A c) := SignedShift.listH_symmetricOn _
