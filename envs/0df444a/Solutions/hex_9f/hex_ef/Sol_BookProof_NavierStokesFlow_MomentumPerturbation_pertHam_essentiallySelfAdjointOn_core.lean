-- Prove2me | solution 1 for BookProof.NavierStokesFlow.MomentumPerturbation.pertHam_essentiallySelfAdjointOn_core
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T19:53:49.268811+00:00
-- url     : https://prove2.me/submissions/7fa1b502-a930-45dd-bd52-d7d048ec3f97

-- Generated from ChapterNavierStokesMomentumPerturbation.lean — solution of BookProof.NavierStokesFlow.MomentumPerturbation.pertHam_essentiallySelfAdjointOn_core
import Mathlib
import Definitions.hex_39.hex_68.Def_ChapterNavierStokesMomentumPerturbation
import Theorems.hex_5d.hex_fc.Thm_BookProof_NavierStokesFlow_MomentumPerturbation_pertHam_symmetricOn
import Theorems.hex_82.hex_4f.Thm_BookProof_NavierStokesFlow_MomentumPerturbation_pertHam_relative_bound
import Theorems.hex_5e.hex_61.Thm_BookProof_NavierStokesFlow_MomentumPerturbation_pertHam_commForm_bound
import Theorems.hex_4e.hex_5f.Thm_BookProof_NavierStokesFlow_IkebeKato_essentiallySelfAdjointOn_finiteModes_of_farisLavine_bounds
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
open BookProof.NavierStokesFlow
open BookProof.NavierStokesFlow.MomentumPerturbation





open LpNat BookProof.FarisLavine IkebeKato

variable {ι : Type*}

variable {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem solution (c : ι → ℝ) (hc : ∀ k, 1 ≤ c k)
    (u w : maxDom c) :
    EssentiallySelfAdjointOn (lpFiniteModes ι)
      ((pertHam c (u : L2I ι) (w : L2I ι)).comp
        (Submodule.inclusion (finiteModes_le_maxDom c))) := by

  refine essentiallySelfAdjointOn_finiteModes_of_farisLavine_bounds c
    (fun k => le_trans zero_le_one (hc k)) (pertHam c (u : L2I ι) (w : L2I ι))
    2 (2 * (2 * (‖(u : L2I ι)‖ * ‖(w : L2I ι)‖)) ^ 2)
    (2 * (‖(u : L2I ι)‖ * ‖diagMax c w‖ + ‖(w : L2I ι)‖ * ‖diagMax c u‖))
    (pertHam_symmetricOn c _ _) (by positivity)
    (pertHam_relative_bound c _ _) (pertHam_commForm_bound c hc u w)
