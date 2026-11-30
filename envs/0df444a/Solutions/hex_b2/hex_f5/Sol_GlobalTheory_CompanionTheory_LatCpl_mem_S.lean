-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.mem_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:04:09.815756+00:00
-- url     : https://prove2.me/submissions/593d13ab-b294-4021-8444-1f376aa9f21c

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete
import Theorems.hex_60.hex_ae.Thm_GlobalTheory_CompanionTheory_LatCpl_span_mono
import Theorems.hex_6c.hex_53.Thm_GlobalTheory_CompanionTheory_LatCpl_sub_le_S
import Theorems.hex_97.hex_9f.Thm_GlobalTheory_CompanionTheory_LatCpl_S_push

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
namespace GlobalTheory.CompanionTheory.LatCpl
theorem _root_.solution {m : ℕ} (h : Hyp f ξ l m) {i : ℕ} (hi : i ≤ m) {x : B} (hx : x ∈ sub f ξ l M)
    (hx' : x ∈ Ideal.span {f ξ ^ i}) : x ∈ S f ξ l M i := by
  induction i with
  | zero => exact sub_le_S f ξ l M hx
  | succ i ih =>
    exact S_push M h hi (ih (by omega) (span_mono f ξ i.le_succ hx')) hx'
end GlobalTheory.CompanionTheory.LatCpl
