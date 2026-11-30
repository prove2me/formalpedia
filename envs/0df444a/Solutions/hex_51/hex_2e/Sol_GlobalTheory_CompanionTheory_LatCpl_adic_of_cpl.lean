-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.adic_of_cpl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:52:44.531596+00:00
-- url     : https://prove2.me/submissions/d6076d41-d75d-4976-883c-e3ee5abfee62

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_a9.hex_ed.Thm_GlobalTheory_CompanionTheory_LatCpl_smodEq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCpl
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution {R : Type*} [CommRing R] (l : ℕ) (h : Cpl l R) : IsAdicComplete (Ideal.span {(l : R)}) R := by
  refine { haus' := fun x hx => ?_, prec' := fun s hs => ?_ }
  · exact h.1 x fun n => by
      obtain ⟨y, hy⟩ := (smodEq_iff l n x 0).1 (hx n)
      exact ⟨y, by rwa [sub_zero] at hy⟩
  · obtain ⟨L, hL⟩ := h.2 s fun n => (smodEq_iff l n _ _).1 (hs n.le_succ).symm
    exact ⟨L, fun n => ((smodEq_iff l n _ _).2 (hL n)).symm⟩
end GlobalTheory.CompanionTheory.LatCpl
