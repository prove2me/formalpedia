-- Prove2me | solution 1 for GlobalTheory.T.mem_phiModuleLattice_of_adic_series_prime_pow_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:06.853093+00:00
-- url     : https://prove2.me/submissions/ec06ba92-d902-48ef-8ba7-90fc8be1b627

import Mathlib
import Definitions.hex_0c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPhiModuleLatticeOfAdicSeriesPrimePowTerms
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_ba.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPhiModuleLatticeOfAdicSeriesPrimePowTermsStatement
import Theorems.hex_70.hex_81.Thm_GlobalTheory_BK_PhiMod_mem_MM_of_series


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] (P : PhiMod O K l e a ι), ∀ (w : Vec K a ι) (t : ℕ → Vec K a ι), (∀ n, ∃ v ∈ P.MM, t n = (l : K) ^ n • v) → (∀ m, w - ∑ n ∈ Finset.range m, t n ∈ uPow K a ι m) → w ∈ P.MM := by
  first | exact @GlobalTheory.BK.PhiMod.mem_MM_of_series | exact GlobalTheory.BK.PhiMod.mem_MM_of_series | (intros; apply GlobalTheory.BK.PhiMod.mem_MM_of_series <;> assumption)
end _root_.GlobalTheory.T
