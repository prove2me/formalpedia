-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.smodEq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:15.047028+00:00
-- url     : https://prove2.me/submissions/e5055b43-3a88-41d2-b201-ec3214ae502d

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete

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
theorem _root_.solution {R : Type*} [CommRing R] (l n : ℕ) (x y : R) :
    x ≡ y [SMOD (Ideal.span {(l : R)} ^ n • (⊤ : Submodule R R))] ↔ ∃ z : R, x - y = l ^ n • z := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [← ha, nsmul_eq_mul, Nat.cast_pow, mul_comm]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha, nsmul_eq_mul, Nat.cast_pow, mul_comm]⟩
end GlobalTheory.CompanionTheory.LatCpl
