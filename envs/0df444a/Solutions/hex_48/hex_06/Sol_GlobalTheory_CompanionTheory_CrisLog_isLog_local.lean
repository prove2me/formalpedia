-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CrisLog.isLog_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:07:45.917153+00:00
-- url     : https://prove2.me/submissions/3bb6eef0-042c-4604-8902-d457e6ce1d43

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_14.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLogUnique
import Theorems.hex_c0.hex_33.Thm_GlobalTheory_CompanionTheory_CrisLog_dpw_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrisLog
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.CrisLog
theorem _root_.solution (A : PAlg l) (n : ℕ) (e w w' : A.W) (y y' : A.Acr n) (he : IsIdempotentElem e)
    (h : e * w = e * w') (hy : IsLog A n w y) (hy' : IsLog A n w' y') :
    A.toAcr n e * y = A.toAcr n e * y' := by
  obtain ⟨g, hg, rfl⟩ := hy
  obtain ⟨g', hg', rfl⟩ := hy'
  have h1 : e * (w - 1) = e * (w' - 1) := by rw [mul_sub, mul_sub, h]
  have h2 : ∀ k, algebraMap A.W A.Acr0 e * g (k + 1) = algebraMap A.W A.Acr0 e * g' (k + 1) := fun k =>
    Subtype.ext (by
      change algebraMap A.W (WL l A.A) e * (g (k + 1)).1 = algebraMap A.W (WL l A.A) e * (g' (k + 1)).1
      rw [hg, hg']
      exact dpw_idem k he h1)
  have h3 : ∀ k, A.toAcr n e * A.mkAcr n (g (k + 1)) = A.toAcr n e * A.mkAcr n (g' (k + 1)) := fun k => by
    have := congrArg (A.mkAcr n) (h2 k)
    rwa [map_mul, map_mul] at this
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, h3 k, mul_left_comm]
end GlobalTheory.CompanionTheory.CrisLog
