-- Prove2me | solution 1 for Formalism.MainNotions.N.PlaceLabelTeichmuller.BB_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:31:58.203446+00:00
-- url     : https://prove2.me/submissions/96328b87-23a6-40ca-bf87-80db33ee7b31

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
import Theorems.hex_39.hex_4b.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_mem_BB_iff
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_dc.hex_b5.Thm_Formalism_MainNotions_N_CuspidalLatticeIdempotents_algBB_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable {g : ℕ} [Fact g.Prime]
namespace Formalism.MainNotions.N.PlaceLabelTeichmuller
theorem _root_.solution (N l : ℕ) : l ∈ Formalism.CyclotomicNorms.BB N g ↔ l ∈ Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.BB g N := by
  constructor
  · intro h
    exact Finset.mem_coe.mp (CuspidalLatticeIdempotents.algBB_sub g N (Fact.out : g.Prime).two_le h)
  · intro h
    rcases (Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.mem_BB_iff g N l).mp h with h | ⟨-, hp, d, hd, hlt⟩
    · exact Or.inl h
    · exact Or.inr ⟨d, (Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2, hp, hlt⟩
end Formalism.MainNotions.N.PlaceLabelTeichmuller
