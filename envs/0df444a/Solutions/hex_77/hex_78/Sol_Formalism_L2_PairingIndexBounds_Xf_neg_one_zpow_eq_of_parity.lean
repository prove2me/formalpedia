-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.neg_one_zpow_eq_of_parity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:40.708163+00:00
-- url     : https://prove2.me/submissions/895d0db3-7639-4bdd-bcf5-787837366117

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Theorems.hex_08.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_neg_one_zpow_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf
theorem _root_.solution {m m' : ℤ} (h : (Even m ↔ Even m')) : (-1 : ℂ) ^ m = (-1 : ℂ) ^ m' := by
  apply Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.neg_one_zpow_congr
  rw [Int.even_sub]; exact h
end Formalism.L2.PairingIndexBounds.Xf
