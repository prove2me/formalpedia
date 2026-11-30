-- Prove2me | solution 1 for BookProof.TwoParticleSector.mem_fermionic_iff
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-10T16:35:07.291931+00:00
-- url     : https://prove2.me/submissions/62836454-14ae-4624-92e2-75fe19bbde59

-- Generated from ChapterTwoParticleSectorEsa.lean — solution of BookProof.TwoParticleSector.mem_fermionic_iff
import Mathlib
import Definitions.hex_23.hex_5f.Def_ChapterTwoParticleSectorEsa
import Theorems.hex_11.hex_06.Thm_BookProof_TwoParticleSector_swapH_involutive
import Theorems.hex_a9.hex_2b.Thm_BookProof_ReducedEsa_mem_sector_asymProj_iff
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_4a.hex_2a.Def_ChapterGraphCoreTransfer
import Definitions.hex_48.hex_d2.Def_ChapterReducingSubspaceEsa
import Definitions.hex_ff.hex_08.Def_ChapterTensorGraphCore
open BookProof.TwoParticleSector




open scoped TensorProduct
open BookProof.FarisLavine BookProof.GraphCore BookProof.ReducedEsa BookProof.TensorCore

noncomputable section

variable (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
variable {X}
variable (Hs : IPSpace) (D₂ : Submodule ℂ Hs.carrier)
variable (A : D₂ →ₗ[ℂ] Hs.carrier)
variable (D : Submodule ℂ Hs.carrier)

set_option maxHeartbeats 1000000 in
theorem solution {x : (Hs.pow 2).carrier} :
    x ∈ sector (fermionicProj Hs) ↔ swapH Hs x = -x := mem_sector_asymProj_iff (swapH_involutive Hs)
