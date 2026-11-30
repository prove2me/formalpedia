-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.ps_ph_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:53:40.235748+00:00
-- url     : https://prove2.me/submissions/8124e70e-a328-4c1a-a60e-1bc04d37dfdb

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
import Theorems.hex_aa.hex_1e.Thm_PositivityTheory_KB_SimplicialChains_chMap_single
import Theorems.hex_27.hex_02.Thm_PositivityTheory_KB_SimplicialChains_ph_single
import Theorems.hex_8b.hex_81.Thm_PositivityTheory_KB_SimplicialChains_ps_single
import Theorems.hex_4c.hex_fa.Thm_PositivityTheory_KB_SimplicialChains_partialProd_rat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]
namespace PositivityTheory.KB.SimplicialChains
theorem _root_.solution (n : ℕ) (x : Fin (n + 1) → G) :
    ps n (ph n (Finsupp.single x 1)) = chMap ((x 0)⁻¹ * ·) (n + 1) (Finsupp.single x 1) := by
  rw [ph_single, ps_single, partialProd_rat, chMap_single]
  rfl
end PositivityTheory.KB.SimplicialChains
