-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.isAdicComplete_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:14:32.113327+00:00
-- url     : https://prove2.me/submissions/2aaf9da2-b709-4617-93b4-374c6f1ca981

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_8c.hex_87.Thm_GlobalTheory_CompanionTheory_LatCpl_Cpl_of_subsingleton
import Theorems.hex_51.hex_2e.Thm_GlobalTheory_CompanionTheory_LatCpl_adic_of_cpl
import Theorems.hex_30.hex_0b.Thm_GlobalTheory_CompanionTheory_LatCpl_cpl_F
import Theorems.hex_cc.hex_17.Thm_GlobalTheory_CompanionTheory_LatCpl_F_zero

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
open CrystallineSemistableComparison.Pb.Lat
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
variable {f ξ l}
variable (f ξ l)
variable {f ξ l}
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution {m : ℕ} (h : Hyp f ξ l m) :
    IsAdicComplete (Ideal.span {(l : A f ξ l M)}) (A f ξ l M) := by
  refine adic_of_cpl l ?_
  refine Cpl.ext (Q := PUnit.{1}) (F f ξ l M 0).subtype 0 Subtype.val_injective
    (fun _ => ⟨0, rfl⟩) (fun x => ⟨fun _ => ⟨⟨x, F_zero M x⟩, rfl⟩, fun _ => rfl⟩)
    (fun _ _ _ => rfl) (cpl_F M h m 0 (by omega)) (Cpl.of_subsingleton l _)
end GlobalTheory.CompanionTheory.LatCpl
