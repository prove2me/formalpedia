-- Prove2me | solution 1 for GlobalTheory.T.rank_increase_of_non_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:58:35.372345+00:00
-- url     : https://prove2.me/submissions/a3b322d4-4894-4090-8c15-0197e449b338

import Mathlib
import Definitions.hex_14.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankIncreaseOfNonSpan
import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RankIncreaseOfNonSpanStatement
import Theorems.hex_7c.hex_2c.Thm_GlobalTheory_lt_of_notMem_ratSpan_of_mem_ratSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Type) [AddCommGroup X] (m m' : ℕ) (δ : Fin m → LinearMap.BilinForm ℤ X) (ε : Fin m' → LinearMap.BilinForm ℤ X) (w : LinearMap.BilinForm ℤ X), LinearIndependent ℤ δ → (¬ ∃ (M : ℕ) (a : Fin m → ℤ), 0 < M ∧ (M : ℤ) • w = ∑ i, a i • δ i) → (∀ j, ∃ (k : ℕ) (c : Fin m' → ℤ), 0 < k ∧ (k : ℤ) • δ j = ∑ i, c i • ε i) → (∃ (k : ℕ) (c : Fin m' → ℤ), 0 < k ∧ (k : ℤ) • w = ∑ i, c i • ε i) → m < m' := by
  first | exact @GlobalTheory.lt_of_notMem_ratSpan_of_mem_ratSpan | exact GlobalTheory.lt_of_notMem_ratSpan_of_mem_ratSpan | (intros; apply GlobalTheory.lt_of_notMem_ratSpan_of_mem_ratSpan <;> assumption)
end _root_.GlobalTheory.T
