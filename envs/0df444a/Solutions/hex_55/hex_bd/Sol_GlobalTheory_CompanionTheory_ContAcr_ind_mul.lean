-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContAcr.ind_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:16:22.570486+00:00
-- url     : https://prove2.me/submissions/c00bd57c-e3be-4c4c-a739-aad7ac78d8f6

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
import Theorems.hex_dd.hex_ef.Thm_GlobalTheory_CompanionTheory_ContAcr_ind_mem
import Theorems.hex_87.hex_2d.Thm_GlobalTheory_CompanionTheory_ContAcr_ind_not_mem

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
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
variable {l : ℕ} [Fact l.Prime] (A : PAlg l) {Γ : Type} [TopologicalSpace Γ]
namespace GlobalTheory.CompanionTheory.ContAcr
theorem _root_.solution (V W : Clopens Γ) : ind A (V ⊓ W) = ind A V * ind A W := by
  refine Subtype.ext (funext fun z => ?_)
  change (ind A (V ⊓ W)).1 z = (ind A V).1 z * (ind A W).1 z
  by_cases hV : z ∈ V
  · by_cases hW : z ∈ W
    · rw [ind_mem A _ (show z ∈ V ⊓ W from ⟨hV, hW⟩), ind_mem A V hV, ind_mem A W hW, one_mul]
    · rw [ind_not_mem A _ (show z ∉ V ⊓ W from fun h => hW h.2), ind_not_mem A W hW, mul_zero]
  · rw [ind_not_mem A _ (show z ∉ V ⊓ W from fun h => hV h.1), ind_not_mem A V hV, zero_mul]
end GlobalTheory.CompanionTheory.ContAcr
