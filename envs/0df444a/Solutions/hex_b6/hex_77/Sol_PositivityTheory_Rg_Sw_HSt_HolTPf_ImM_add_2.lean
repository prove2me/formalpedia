-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.HSt.HolTPf.ImM_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:27:58.072662+00:00
-- url     : https://prove2.me/submissions/b12db2d3-bf50-4ce9-93df-4eb0a8ba4028

import Definitions.hex_38.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolTBase
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.HolTPf
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.LVs.HolB
variable {n : ℕ}
theorem solution (W W' : Fin n → Fin n → ℂ) : ImM (W + W') = ImM W + ImM W' := by 
  ext i j
  simp [ImM]
  ring
