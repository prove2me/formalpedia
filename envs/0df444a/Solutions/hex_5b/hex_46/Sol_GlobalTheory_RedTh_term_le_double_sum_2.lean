-- Prove2me | solution 2 for GlobalTheory.RedTh.term_le_double_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:21:19.151753+00:00
-- url     : https://prove2.me/submissions/52eeb4a1-3bdc-4085-a5f8-aa6fa3baa559

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_71.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelUnipotentInverseEntriesBoundedStatement
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedIntMatrixTriangularGramAdjointWeightedSqStatement
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelDomainLowerBlockEqZeroOfLargeGapStatement
import Definitions.hex_ce.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedEntriesBoundedSiegelReduced

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.RedTh
namespace GlobalTheory.RedTh
theorem _root_.solution {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ p q, 0 ≤ f p q) (p q : Fin n) :
    f p q ≤ ∑ p, ∑ q, f p q := by
  calc f p q ≤ ∑ q, f p q := Finset.single_le_sum (fun q _ => hf p q) (Finset.mem_univ q)
    _ ≤ ∑ p, ∑ q, f p q := Finset.single_le_sum (f := fun p => ∑ q, f p q)
        (fun p _ => Finset.sum_nonneg fun q _ => hf p q) (Finset.mem_univ p)
end GlobalTheory.RedTh
