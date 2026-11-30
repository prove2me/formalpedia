-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Rec.ccE_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:31:16.50419+00:00
-- url     : https://prove2.me/submissions/f1bd6e03-56ae-4b22-8ed7-a26916b25b50

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_56.hex_57.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_CentralCharacterLocalHolds
import Theorems.hex_16.hex_64.Thm_Formalism_L2_PairingIndexBounds_Rec_kE_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators nonZeroDivisors
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Mv Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace Formalism.L2.PairingIndexBounds.Rec
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (hcc : IsCurveIdeal D cc) : ccE D cc ≠ ⊥ := by
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcc.1
  intro h
  have := kE_mem D cc c hc
  rw [h, Ideal.mem_bot] at this
  apply hc0
  have h2 : ((c : D.host.K) : D.host.E) = 0 := congrArg Subtype.val this
  have h3 : (c : D.host.K) = 0 := by exact_mod_cast h2
  exact_mod_cast h3
end Formalism.L2.PairingIndexBounds.Rec
