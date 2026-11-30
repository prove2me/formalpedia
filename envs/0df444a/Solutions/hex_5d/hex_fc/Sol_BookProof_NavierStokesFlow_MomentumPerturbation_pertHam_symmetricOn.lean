-- Prove2me | solution 1 for BookProof.NavierStokesFlow.MomentumPerturbation.pertHam_symmetricOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T18:09:42.98345+00:00
-- url     : https://prove2.me/submissions/54439865-2c3c-446f-bd32-f82267ad4e5c

-- Generated from ChapterNavierStokesMomentumPerturbation.lean — solution of BookProof.NavierStokesFlow.MomentumPerturbation.pertHam_symmetricOn
import Mathlib
import Definitions.hex_39.hex_68.Def_ChapterNavierStokesMomentumPerturbation
import Theorems.hex_58.hex_8a.Thm_BookProof_NavierStokesFlow_MomentumPerturbation_rankTwo_symmetric
import Theorems.hex_9f.hex_bf.Thm_BookProof_NavierStokesFlow_IkebeKato_diagMax_symmetricOn
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.MomentumPerturbation





open LpNat BookProof.FarisLavine IkebeKato

variable {ι : Type*}

variable {ι : Type*}


@[simp] private theorem pertHam_apply (c : ι → ℝ) (u w : L2I ι) (x : maxDom c) :
    pertHam c u w x = diagMax c x + rankTwo u w (x : L2I ι) := rfl

set_option maxHeartbeats 1000000 in
theorem solution (c : ι → ℝ) (u w : L2I ι) :
    SymmetricOn (maxDom c) (pertHam c u w) := by

  intro x y
  simp only [pertHam_apply, inner_add_left, inner_add_right]
  rw [diagMax_symmetricOn c x y, rankTwo_symmetric u w (x : L2I ι) (y : L2I ι)]
