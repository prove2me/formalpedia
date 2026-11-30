-- Prove2me | solution 1 for BookProof.NavierStokesFlow.AffineFiber.affH_symmetricOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T22:08:52.246729+00:00
-- url     : https://prove2.me/submissions/fd81b287-57d7-4b2d-a0b8-7b9647e798b8

-- Generated from ChapterNavierStokesAffineFiberEsa.lean — solution of BookProof.NavierStokesFlow.AffineFiber.affH_symmetricOn
import Mathlib
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Theorems.hex_68.hex_4d.Thm_BookProof_NavierStokesFlow_AffineFiber_PairShift_pairH_symmetricOn
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_47.hex_a2.Def_ChapterNavierStokesHermiteFarisLavine
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.AffineFiber



open scoped ENNReal



open LpNat BookProof.FarisLavine IkebeKato HermiteFarisLavine ShiftHamiltonian

variable {ι : Type*}

variable {ι : Type*}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {D : Submodule ℂ F}
variable (P : PairShift ι)

set_option maxHeartbeats 1000000 in
theorem solution {κ c : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) :
    SymmetricOn (maxDom (oscSymbol (affMu κ c))) (affH hκ hc) := PairShift.pairH_symmetricOn (affData hκ hc)
