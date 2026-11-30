-- Prove2me | solution 1 for PositivityTheory.KB.SimplicialChains.partialProd_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:38:20.452607+00:00
-- url     : https://prove2.me/submissions/63e96be7-aaa1-4126-a83b-a710380498e6

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc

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
theorem _root_.solution {n : ℕ} (x : Fin (n + 1) → G) :
    Fin.partialProd (rat x) = fun k => (x 0)⁻¹ * x k := by
  funext k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih => rw [Fin.partialProd_succ, ih, rat, mul_assoc, mul_inv_cancel_left]
end PositivityTheory.KB.SimplicialChains
